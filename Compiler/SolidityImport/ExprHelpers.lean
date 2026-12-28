import Lean
import Compiler.Sha256.Engine
import Compiler.Keccak.Sponge
import Compiler.Hex
import Compiler.SolidityImport.Access
import Compiler.SolidityImport.Profile
import Compiler.SolidityImport.Quote
import Compiler.SolidityImport.Report
import Compiler.SolidityImport.AbiRootLowering
import Compiler.SolidityImport.AbiMemoryDecode
import Compiler.SolidityImport.AbiEncoding
import Compiler.SolidityImport.TypesAndRecords
import Compiler.SolidityImport.TransportBarriers
import Compiler.SolidityImport.LibraryCallGuard
import Compiler.SolidityImport.YulBufferMcopy

open Lean Meta Elab Command

namespace Compiler.CompilationModel.SolidityImport

/-!
# Solidity Import Expression, Type, and Yul Helpers

Extracted expression, literal, operator, type-resolution, and Yul-slice helpers
for the Solidity frontend importer, equipped with a 3-layer `ExprHelperMetaSpec`
bundle (universal specification, 1–3 line projection corollaries, and `by decide`
executable witnesses).
-/

def field (j : Json) (key : String) : MetaM Json :=
  match j.getObjVal? key with
  | .ok v => pure v
  | .error e => throwError "{e}"

def field? (j : Json) (key : String) : Option Json :=
  (j.getObjVal? key).toOption

def str (j : Json) : MetaM String :=
  match j.getStr? with
  | .ok v => pure v
  | .error e => throwError "{e}"

def arr (j : Json) : MetaM (Array Json) :=
  match j.getArr? with
  | .ok v => pure v
  | .error e => throwError "{e}"

def bool (j : Json) : MetaM Bool :=
  match j.getBool? with
  | .ok v => pure v
  | .error e => throwError "{e}"

def flexNat (j : Json) : MetaM Nat := do
  match j.getNat? with
  | .ok n => pure n
  | .error _ =>
      match j.getStr? with
      | .ok s =>
          match s.toNat? with
          | some n => pure n
          | none => throwError "not a nat: {s}"
      | .error e => throwError "{e}"

def nodeKind (j : Json) : MetaM String := do
  str (← field j "nodeType")

def typeString (j : Json) : MetaM String := do
  str (← field (← field j "typeDescriptions") "typeString")

def optStr (j : Json) (key : String) : Option String :=
  match field? j key with
  | some v => v.getStr?.toOption
  | none => none

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

def sha256Hex (bytes : ByteArray) : String :=
  (Sha256Engine.sha256 bytes).data.foldl (init := "") fun acc byte =>
    acc.push (hexDigit (byte.toNat / 16)) |>.push (hexDigit (byte.toNat % 16))

/-- Marker type of `Env.helperResult` while a named `bytes memory` helper
result is bound; no Solidity scalar type has this spelling. -/
def namedBytesResultMarker : String := "bytes memory#named"

/-- Marker type of `Env.helperResult` while a helper returning a memory struct
with `bytes` members is inlined; the binding holds the struct pointer. -/
def bytesStructResultMarker : String := "struct memory#bytes"

/-- Whether `helperResult` binds a memory pointer rather than a scalar word. -/
def isPointerResultMarker (ty : String) : Bool :=
  ty == namedBytesResultMarker || ty == bytesStructResultMarker

/-- Kind of inline-assembly scratch-arena operation recorded for whole-root verification. -/
inductive YulArenaSiteKind where
  | freePointerRead (resultBinding : String)
  | freePointerWrite (operand : Expr)
  | computedMload (operand : Expr)
  | computedMstore (operand : Expr)
  | zeroFillCalldatacopy (dstOperand : Expr) (srcOperand : Expr) (lenOperand : Expr) (srcNode : Json)

/-- Recorded inline-assembly scratch-arena site awaiting whole-root provenance and isolation checks. -/
structure YulArenaSite where
  kind : YulArenaSiteKind
  node : Json
  file : String
  stack : List Nat

/-- Active non-bumping inline-assembly scratch base (`let m := mload(0x40)`) whose lifetime
is confined to its declaring Yul block and whose writes are statically bounded and tracked
by byte bitmask for `keccak256`. -/
structure YulScratchBase where
  yulName : String
  binding : String
  declNode : Json
  writtenBytes : Nat := 0
  sawKeccak : Bool := false

/-- Root-sticky state for inline-assembly scratch-arena checks, stored on `BytesStructEnv` so
`Env` stays below Lean 4.31's 1024-byte small-constructor allocator limit (`mi_malloc_small`). -/
structure YulArenaRootState where
  sites : Array YulArenaSite := #[]
  /-- Per-root scalarized `Struct memory` allocations `(startBinding, memberBindings)`,
      never cleared on block or helper scope exit. -/
  flatStructAllocs : Array (String × Array String) := #[]
  /-- Additional `Struct memory` member bindings (such as inlined helper `Struct memory` parameters)
      that copy or alias a caller's `Struct memory` value without bumping `0x40`. -/
  flatStructMemberVars : Array String := #[]
  /-- True if any block or helper in the current root bound a high-level `memory` buffer/array/struct
      whose scope entry was later restored. -/
  usedScopedHighLevelMemory : Bool := false
  /-- Block-scoped flag tracking whether a literal `mstore` in the current Yul block has dirtied
      `[0x40, 0x60)` without restoring `0x40`. -/
  yulFreePointerDirty : Bool := false
  /-- Block-scoped non-bumping `let m := mload(0x40)` scratch base for bounded write+keccak. -/
  yulScratchBase : Option YulScratchBase := none

/-- A user-defined Yul function declared in an inline-assembly block (`YulFunctionDefinition`).
Its body is inlined at every call site: the importer has no Yul call stack, so `leave` exits the
innermost *inlined* function. -/
structure YulFunDef where
  /-- The function's Yul name. -/
  name : String
  /-- Source location of the declaration, so a recursive call is reported at the call too. -/
  src : String
  /-- The `YulFunctionDefinition` AST node. -/
  node : Json
  /-- Number of enclosing function scopes at the declaration: the frame it lives in plus every
      outer one, so a body sees its own siblings and the enclosing blocks, never an inner block. -/
  scopeDepth : Nat
  /-- Parameter names, in declaration order. -/
  params : Array String
  /-- Return variable names, in declaration order. -/
  returns : Array String

/-- Yul function context: what `leave` and the inlining of a user-defined Yul function need while
the statements of one inline-assembly block are lowered. -/
structure YulFnEnv where
  /-- Exit flag of the innermost user-defined Yul function being inlined whose body may `leave`:
      a `leave` sets it to `1`, and every statement after one that may `leave` (in whatever block,
      `switch` arm or `for` loop it sits) runs only while it is still `0`. -/
  leaveFlag : Option String := none
  /-- Whether the statements being lowered are the body of a user-defined Yul function, where
      `leave` is legal and an assignment may not target a declaration of the enclosing root. -/
  inFunction : Bool := false
  /-- Lexical scopes of the user-defined Yul functions visible here, innermost last: one frame per
      enclosing Yul block that declares functions, so a body sees its own block's functions and the
      enclosing blocks' ones. -/
  funScopes : Array (RBMap String YulFunDef compare) := #[]
  /-- The user-defined Yul functions currently being inlined (name, `src`), innermost first: a call
      to one of them is recursion, which the importer refuses. -/
  callStack : List (String × String) := []
  /-- The name scope at the entry of the inline-assembly block. A user-defined Yul function body
      sees the enclosing Solidity names (constants, `.slot`/`.offset` and locals) but never the
      caller's Yul `let` bindings, so inlining starts from this snapshot. -/
  asmEntryNames : RBMap String Expr compare := RBMap.empty
  /-- Lowering a terminal assembly root (`lowerTerminalAssemblyRoot?`): the block owns memory, which
      the model holds byte for byte, so memory at a statically bounded address is exact. -/
  terminalMemory : Bool := false
  /-- Inclusive bounds `(lo, hi)` of the word a binding holds, for bindings that are never
      reassigned in their scope. Recorded only for a terminal assembly root. -/
  rangeFacts : RBMap String (Nat × Nat) compare := RBMap.empty
  /-- Every Yul name some `YulAssignment` of the terminal assembly block targets, function bodies
      included: a binding declared under one of these names gets no range fact. -/
  terminalAssigned : Array String := #[]
  /-- Closed top-level Yul functions outlined into `CompilationModel` `isInternal := true`
      helpers: maps Yul function name → `(internalHelperName, paramCount, returnCount)`. -/
  outlinedYulFns : RBMap String (String × Nat × Nat) compare := RBMap.empty

structure BytesStructEnv where
  /-- Struct id of a memory-struct helper result with `bytes` members, consulted
      only while `helperResult` carries `bytesStructResultMarker`. -/
  helperStructSid : Nat := 0
  allocatingBytesMember : Bool := false
  headeredConcatAssign : Bool := false
  bytesStructStoredSites : Array (Expr × Json × String × List Nat) := #[]
  bytesStructLoadedPtrs : Array String := #[]
  unheaderedByteDataBindings : Array String := #[]
  unheaderedCopyEdges : Array (String × Expr) := #[]
  zeroSlotByteDataBindings : Array String := #[]
  usedBytesMemberStruct : Bool := false
  firstInlineAssembly : Option (Json × String × List Nat) := none
  newBytesLocals : Array Nat := #[]
  /-- Outlined `isInternal := true` helpers emitted from closed `YulFunctionDefinition`s inside
      terminal inline-assembly roots (`lowerTerminalAssemblyRoot?`). -/
  outlinedYulHelpers : Array FunctionSpec := #[]
  suppressHeaderedBytes : Bool := false
  /-- Data-pointer bindings of `bytes memory` buffers whose memory past their runtime
      length (or at `data` when empty) does not match solc's word-padded layout, such as
      `extract_returndata` of a low-level `staticcall` (`checkYulByteWordLoads`). -/
  unpaddedByteDataBindings : Array String := #[]
  /-- `(pointer, mloadNode, file, stack)` of every inline-assembly word load from a
      `bytes memory` buffer's payload (`yulByteBufferLoad?`), rechecked over the whole body. -/
  yulByteWordLoadSites : Array (Expr × Json × String × List Nat) := #[]
  /-- `(srcPtr, siteNode, file, stack, isLinkedCopy)` of every memory-to-memory
      `copyLinkedBytesBuffer` (`true`) or memory-backed byte-index read `b[i]` (`false`)
      in the current root, rechecked against `shortStringPtrVars`. -/
  linkedBytesCopySites : Array (Expr × Json × String × List Nat × Bool) := #[]
  /-- Data-pointer bindings of `bytes memory` buffers decoded from linked library returns
      (empty returns point at `0x60` in `solc`, so raw Yul payload word loads fail closed). -/
  linkedReturnByteDataBindings : Array String := #[]
  /-- Inline-assembly scratch-memory arena state in the current root (`checkYulArenaSites`). -/
  arenaState : YulArenaRootState := {}
  /-- Keep the Yul function context in this sub-record, so the outer `Env` constructor stays
      within Lean 4.31's small-object allocator limit. -/
  yulFns : Option YulFnEnv := none
  /-- `returns (S[] memory)` (`functionStructArrayReturn?`): the element struct
  id, its `string`/`bytes`-member schema (`none` for a flat scalar struct) and
  the named result's declaration id. On `BytesStructEnv` because `Env` is at
  Lean 4.31's small-constructor allocator limit (see `YulArenaRootState`). -/
  rootStructArrayReturn : Option (Nat × Option (List AbiSchema.Member) × Option Nat) := none
  /-- Active single-return `T[][] memory` internal helper result (`inlineNestedArrayFn`).
  Kept on `BytesStructEnv` so `structure Env` stays below Lean 4.31's 1024-byte limit. -/
  nestedArrayHelperResult : Option NestedMemArray := none
  /-- `returns (T[][] memory)` (`functionNestedArrayReturn?`): scalar element type string,
  model element type, ABI scalar kind, and optional named result declaration id. -/
  rootNestedArrayReturn : Option (String × ParamType × SolidityAbi.ScalarKind × Option Nat) := none

/-- Survey-mode channel (`Profile.collectUnsupported`). It is made of `IO.Ref`s
so that what it records survives the `StateT` rollback of a failed statement. -/
structure UnsupportedSink where
  /-- The last `failAt` site: its rendered message, the construct, and the
  declarations its node reads. -/
  pending : IO.Ref (Option (String × UnsupportedConstruct × Array Nat))
  /-- Constructs recorded for the current root, in lowering order. -/
  recorded : IO.Ref (Array UnsupportedConstruct)
  /-- Declarations (id, name) bound by statements skipped in the current root. -/
  skippedDecls : IO.Ref (Array (Nat × String))

/-- Scoped cursor/alias and fixed-size storage-array state bundled into a sub-record so
`Env` stays below Lean 4.31's 1024-byte small-constructor allocator limit (`mi_malloc_small`). -/
structure CursorAndFixedArrayEnv where
  /-- Memory struct parameters bound from a caller's own memory struct: the binding is a copy,
  so member writes and returning the parameter (which alias the caller's struct) are rejected. -/
  byRefFlatStructs : List Nat := []
  /-- Flat memory struct locals currently serving as a bounded `while`-loop cursor whose fields
  may be mutated in place through internal/library helper parameters. -/
  mutableByRefFlatStructs : List Nat := []
  storageFixedArrayVars : RBMap Nat (SPath × Option StructFixedArrayInfo) compare := RBMap.empty
  /-- `bytes calldata` views whose words inline assembly sets (#3106): a named
  multi-return helper result, or a caller local bound to one. Declaration id to the
  `(offset, length)` bindings, which hold exactly the two words solc keeps on the stack
  (no bounds are implied), so only `.length` and Yul `.offset` / `.length` read them. -/
  calldataViews : RBMap Nat (String × String) compare := RBMap.empty

/-- Lowered code-read target site awaiting whole-root self-address verification. -/
structure CodeReadSite where
  operand : Expr
  node : Json
  message : String
  file : String
  stack : List Nat

structure Env extends BytesStructEnv where
  /-- Selected solc pipeline: eager operand order and raw narrow stack words can differ. -/
  viaIR : Bool := true
  /-- Some collected source unit is decoded with ABI coder v1 (`pragma abicoder v1`, or solc
  0.7.6 without `pragma abicoder v2`). Legacy ABI coder v1 copies a calldata array to memory
  raw, without the v2 copy's cleanup. -/
  abiCoderV1 : Bool := false
  sourceNames : List String
  nodeFile : RBMap Nat String compare
  files : RBMap String ByteArray compare
  funs : RBMap Nat Json compare
  funContract : RBMap Nat String compare
  funContractId : RBMap Nat Nat compare := RBMap.empty
  funBases : RBMap Nat (Array Nat) compare := RBMap.empty
  contractNames : RBMap Nat String compare := RBMap.empty
  contractKinds : RBMap Nat String compare := RBMap.empty
  /-- Contracts declared `abstract`. -/
  abstractContracts : Array Nat := #[]
  contractBases : RBMap Nat (Array Nat) compare := RBMap.empty
  contractFuns : RBMap Nat (Array Nat) compare := RBMap.empty
  contractPublicVars : RBMap Nat (Array Nat) compare := RBMap.empty
  contractNodes : RBMap Nat (Array Json) compare := RBMap.empty
  /-- Each contract's `baseContracts` inheritance specifiers, whose arguments run at
  deployment. -/
  contractBaseSpecifiers : RBMap Nat Json compare := RBMap.empty
  /-- Creation bytecode (`evm.bytecode.object`) indexed by `ContractDefinition` AST id,
  collected from `solc` only for concrete contracts referenced via `type(C).creationCode`. -/
  contractCreationCodes : RBMap Nat String compare := RBMap.empty
  linearizedBases : Array Nat := #[]
  duplicateLayoutLabels : Array String := #[]
  structs : RBMap Nat Json compare
  enums : RBMap Nat (Array String) compare := RBMap.empty
  enumByType : RBMap String (Nat × Array String) compare := RBMap.empty
  userValueTypes : RBMap String String compare := RBMap.empty
  userValueTypeById : RBMap Nat String compare := RBMap.empty
  eventDecls : RBMap Nat Json compare
  usedEvents : List (Nat × EventDef)
  errorDecls : RBMap Nat Json compare
  usedErrors : List ErrorDef
  stateVars : RBMap Nat Json compare
  numericConstants : RBMap Nat Json compare := RBMap.empty
  constantStack : List Nat := []
  values : RBMap Nat Expr compare
  paths : RBMap Nat SPath compare
  /-- Reassigned `storage` pointer locals whose mapping key(s) or raw slot are
  held in writable bindings (`MutableStoragePtr`). -/
  mutableStoragePtrs : RBMap Nat MutableStoragePtr compare := RBMap.empty
  snapshots : RBMap Nat (Array Expr) compare := RBMap.empty
  mems : RBMap Nat MemParam compare
  flatStructs : RBMap Nat FlatStructLocal compare := RBMap.empty
  cursorState : CursorAndFixedArrayEnv := {}
  abiElements : RBMap Nat AbiElementLocal compare := RBMap.empty
  calldataBytes : RBMap Nat CalldataBytesParam compare := RBMap.empty
  scalarArrays : RBMap Nat ScalarArrayParam compare := RBMap.empty
  /-- `T[N] memory` parameters and locals, keyed by declaration id. -/
  fixedMemArrays : RBMap Nat FixedMemArray compare := RBMap.empty
  /-- `T[][] memory` parameters and locals, keyed by declaration id. -/
  nestedMemArrays : RBMap Nat NestedMemArray compare := RBMap.empty
  byteBuffers : RBMap Nat EncodedBytes compare := RBMap.empty
  stringBuffers : RBMap Nat EncodedBytes compare := RBMap.empty
  nonLiteralByteLocals : Array Nat := #[]
  /-- Reject word-only external bytes transports throughout a forwarded tuple's call tree. -/
  forwardingBytesTuple : Bool := false
  storageBytesVars : RBMap Nat (String × Expr × Bool) compare := RBMap.empty
  storageDynamicArrayVars : RBMap Nat (String × Expr × String × Option Nat) compare := RBMap.empty
  fnPtrs : RBMap Nat FnPtr compare := RBMap.empty
  bodyAssigned : List Nat := []
  helperResult : Option (String × String) := none
  /-- Exit flag of the innermost inlined helper loop whose body may `break` or
      `continue`: `0` runs the body, `1` skips the rest of this iteration, `2`
      skips every remaining iteration. -/
  loopExit : Option String := none
  /-- Exit flag of the innermost Yul `for` loop body that may `break` or `continue`: `0` keeps
      the current iteration running, `1` means a `continue` fired (skip the rest of the body, then
      run `post` and re-test the condition), `2` means a `break` fired (skip the rest of the body,
      `post` and the re-test). Tracked apart from `loopExit` because a Yul loop can sit inside an
      inlined helper loop, whose own flag a Yul `break` must never touch. -/
  yulLoopExit : Option String := none
  helperReturnId : Option Nat := none
  /-- Size binding of a named `bytes memory` helper result. It is consulted
      only while `helperResult` carries the `bytes memory` marker type, whose
      binding is the buffer's data pointer. -/
  helperBytesSize : String := ""
  multiHelperResults : Option (Array (String × String × Bool)) := none
  flatStructHelperResult : Option (Nat × String × Array (String × String × String) × Bool) := none
  /-- Result variable of the `T[N] memory` helper being inlined. -/
  fixedArrayHelperResult : Option FixedMemArray := none
  /-- Result variable of the `T[] memory` helper being inlined by the general
  (control-flow) array helper path. -/
  dynArrayHelperResult : Option ScalarArrayParam := none
  helperPost : Array Stmt := #[]
  rootIsVoid : Bool := false
  rootReturns : Array Expr := #[]
  rootReturnTypes : Array String := #[]
  rootNamedReturn : Option (Nat × String × String × String) := none
  rootFixedArrayReturn : Option (String × ParamType × Nat) := none
  rootFlatStructReturn : Option (Nat × String × Array (String × String × String) × Bool) := none
  rootMsgDataReturn : Bool := false
  rootDynamicBytesReturn : Option ParamType := none
  /-- The `rootDynamicBytesReturn` parameter is `memory`: returning a calldata
  value converts it to memory (`calldataBytesConversionGuard`). -/
  rootDynamicBytesReturnMemory : Bool := false
  /-- `returns (S memory)` of a struct with dynamic members: its id and schema. -/
  rootDynamicStructReturn : Option (Nat × List AbiSchema.Member × Option Nat) := none
  /-- Return parameter declarations of a root whose ABI return tuple has a
  dynamic `T[] memory`, `bytes` or `string` component
  (`functionDynamicTupleReturn?`): `return` ABI-encodes the tuple in memory. -/
  rootDynamicTupleReturn : Option (Array Json) := none
  publicVarGetterReturns : Array ParamType := #[]
  rootPost : Array Stmt := #[]
  /-- While a modifier whose `_;` sits in a branch or appears more than once is lowered
  (#2846): the modifier's declaration id and the marker statement name that each `_;` of
  that modifier's own body lowers to, before the marker is replaced by a lowered copy of the
  remaining modifiers and the function body. -/
  placeholderMarker : Option (Nat × String) := none
  /-- Markers emitted for `placeholderMarker` so far. -/
  placeholderMarkers : Nat := 0
  modifiers : RBMap Nat Json compare := RBMap.empty
  /-- Function boundaries restore the selected compiler's arithmetic default. -/
  legacyWrapping : Bool := false
  unchecked : Bool := false
  fieldsByName : RBMap String FieldInfo compare
  layoutItems : RBMap String Json compare
  layoutTypes : Json
  /-- solc `transientStorageLayout.types`, for `transient` state variables. -/
  transientLayoutTypes : Json := .null
  /-- Transient state variables the current root's closure accesses. -/
  rootTransientFields : Array String := #[]
  /-- First inline-assembly block in a body the current root's closure lowers that is not
  transient-neutral (`transientNeutralAssembly`). -/
  rootAssembly : Option Json := none
  /-- Parameter declaration IDs of single-statement `tload(slot)`/`tstore(slot, v)` wrappers
  admitted pending lowering-time verification that `slot` resolves to a hashed constant `≥ 2^128`. -/
  paramTransientSlotDecls : Array Nat := #[]
  /-- Trusted shortcuts (`trustedImporterShortcuts`) the current root's lowering applied, in
  order. Reported per root in `FunctionStatus.shortcuts`. -/
  rootShortcuts : Array ShortcutUse := #[]
  /-- `Profile.linkedLibrariesMatchSource`: admit and inline direct linked library calls. -/
  linkedLibrariesMatchSource : Bool := false
  /-- Linked library calls the current root's lowering inlined, in order. Reported per root in
  `FunctionStatus.linkedLibraryCalls`. -/
  rootLinkedLibraryCalls : Array LinkedLibraryCall := #[]
  /-- First Yul `returndatasize()` the current root's lowering reached. An inlined linked
  library call issues no call, so the model's return-data buffer after it is not the
  DELEGATECALL's: a root may not combine both (`admitLinkedLibraryCall`). -/
  rootReturndataRead : Option Json := none
  included : Array FnRec
  projections : Array ProjRec
  opaqueMembers : Array OpaqRec
  usedStructFixedArrays : Array (String × String) := #[]
  usedStructMappings : Array (String × String) := #[]
  usedStructDynamicArrays : Array (String × String) := #[]
  usedRawStorage : Bool := false
  referenced : Array String
  scalarTy : RBMap Nat ParamType compare
  enumBounds : RBMap Nat Nat compare := RBMap.empty
  bytes4Params : Array Nat := #[]
  writableLocals : RBMap Nat String compare := RBMap.empty
  zeroInitLocals : Array Nat := #[]
  rawBindings : RBMap Nat String compare := RBMap.empty
  encodingMemory : Bool := false
  explicitAbi : Bool := false
  next : Nat
  /-- Every binding name allocated in the current root, including its parameters. -/
  bound : List String
  stack : List Nat
  yulNames : RBMap String Expr compare
  yulMemoryArrays : RBMap String String compare := RBMap.empty
  yulMemoryStructs : RBMap String Nat compare := RBMap.empty
  /-- Name-keyed scope (`yulNames`, `yulMemoryArrays`, `yulMemoryStructs`) at the start of
      each `unchecked` helper block flattened into its continuation, indexed by the
      `scope` field of that block's `VerityUncheckedEnd` marker, which restores it. -/
  helperBlockScopes : Array (RBMap String Expr compare × RBMap String String compare ×
    RBMap String Nat compare) := #[]
  yulScratch0 : Bool := false
  yulScratch32 : Bool := false
  /-- Bytes below `0x80` that the current inline-assembly block wrote unconditionally
      (bit `i` is byte `i`), by fixed-address `mstore`s outside any `if` body. -/
  yulWrittenBytes : Nat := 0
  /-- Bindings of `let p := mload(0x40)` saves admitted by `yulFreePointerSave?` in the
      current root: the only destinations a bubbled revert may copy the return data to. -/
  yulFreePointerBindings : Array String := #[]
  /-- Fresh local bindings initialized directly from a `bytes calldata` parameter's
      `lengthBinding`, mapping `localBinding ↦ (declId, cbLengthBinding)`. Used to
      verify `uint256 length = signature.length` before an un-advanced free-pointer
      `calldatacopy` + `staticcall` block (#2920). -/
  calldataLengthAliases : RBMap String (Nat × String) compare := RBMap.empty
  /-- Active Yul `let` cursors over modelled byte-buffer payloads in the current assembly slice. -/
  yulBufCursors : RBMap String YulBufferCursor compare := RBMap.empty
  /-- Yul `let` names declared in the current assembly slice (including buffer cursors). -/
  yulDeclaredNames : Array String := #[]
  /-- Yul buffer-cursor `let` names that are not exposed as scalar `yulNames` values. -/
  yulCursorOnlyNames : Array String := #[]
  /-- `ShortStrings` 32-byte inline-assembly allocations whose `.size` word is user-written. -/
  shortStringBuffers : Array Nat := #[]
  /-- Fresh pointer SSA bindings allocated by `lowerShortStringAllocAssembly?` in the current root. -/
  shortStringPtrVars : Array String := #[]
  /-- Lowered buffer-to-buffer `mcopy` sites in the current root awaiting `Stmt` range proof. -/
  mcopySites : Array McopySite := #[]
  yulByteLoadSites : Array ByteLoadSite := #[]
  newBytesHeaders : Array (String × Nat) := #[]
  /-- AST ids of the typed-interface staticcalls the current statement may
      lower (`admittedInterfaceCallIds` of its whole initializer, right-hand
      side or expression statement). Each id is consumed when lowered. -/
  admittedInterfaceCalls : List Nat := []
  /-- Exact storage enum expression admitted by its consumer: true at ABI return,
      false for the initializer of an unreferenced local. -/
  storageEnumUse : Option (Nat × Bool) := none
  /-- Layouts with a packed enum anywhere in the flattened member list. -/
  enumStructFields : List String := []
  /-- `bytes memory` locals whose initializer begins with a checked CREATE2
      initcode template literal (`DenoteCreate2.templateCost`). -/
  initcodeTemplates : Array Nat := #[]
  /-- Root pointer SSA bindings for `initcodeTemplates` locals (`declId ↦ ptrVar`). -/
  initcodeTemplatePtrs : RBMap Nat String compare := RBMap.empty
  /-- Lowered `create2` sites awaiting whole-root `mcopy` / payload-write taint verification. -/
  create2Sites : Array Create2TemplateSite := #[]
  /-- Byte-buffer payload pointer SSA bindings written in place by non-`mcopy` operations
      (e.g. Yul `call`/`staticcall` output ranges or `bytes memory` element stores). -/
  clobberPtrVars : Array String := #[]
  /-- True when any `bytes`-member memory struct element (`s.b[i] = ...` or `delete s.b[i]`)
      is mutated in place in the current root. -/
  hasStructBytesElemWrite : Bool := false
  /-- Scalar bindings that may hold the executing contract's address: bound or
      assigned a value that mentions `address(this)` (`Expr.contractAddress`) or
      another such binding. Code reads of them are rejected (`mayBeSelfAddress`). -/
  selfAddressBindings : Array String := #[]
  /-- Account operands of the code reads lowered so far in the current root, with the
      node, message, file and call stack of their rejection (`checkCodeReadTargets`). -/
  codeReadSites : Array CodeReadSite := #[]
  /-- Result bindings of the code-hash reads lowered so far in the current root, with their
      nodes (`checkCodeReadTargets` rejects those that run after an account change). -/
  codeHashSites : Array (String × Json) := #[]
  /-- `address` bindings that an inline-assembly assignment set to the cleaned
      form of a possibly dirty word (`cleanYulNarrowWord?`). -/
  yulCleanedNarrowBindings : Array String := #[]
  /-- Bindings read by a Yul identifier in the current root, with the reading node
      (`checkYulCleanedNarrowReads`). -/
  yulBindingReadSites : Array (String × Json) := #[]
  currentFile : String
  /-- Set only under `Profile.collectUnsupported`; `none` keeps the
  first-failure behavior. -/
  unsupportedSink : Option UnsupportedSink := none

/-- The Yul function context of this root: empty until an inline-assembly block installs one. -/
def Env.yulFnsGet (e : Env) : YulFnEnv := e.yulFns.getD {}

abbrev Env.byRefFlatStructs (e : Env) : List Nat :=
  e.cursorState.byRefFlatStructs

abbrev Env.mutableByRefFlatStructs (e : Env) : List Nat :=
  e.cursorState.mutableByRefFlatStructs

abbrev Env.calldataViews (e : Env) : RBMap Nat (String × String) compare :=
  e.cursorState.calldataViews

abbrev Env.storageFixedArrayVars (e : Env) :
    RBMap Nat (SPath × Option StructFixedArrayInfo) compare :=
  e.cursorState.storageFixedArrayVars

def Env.init : Env where
  sourceNames := []
  nodeFile := RBMap.empty
  files := RBMap.empty
  funs := RBMap.empty
  funContract := RBMap.empty
  structs := RBMap.empty
  eventDecls := RBMap.empty
  usedEvents := []
  errorDecls := RBMap.empty
  usedErrors := []
  stateVars := RBMap.empty
  values := RBMap.empty
  paths := RBMap.empty
  mems := RBMap.empty
  fieldsByName := RBMap.empty
  layoutItems := RBMap.empty
  layoutTypes := Json.null
  included := #[]
  projections := #[]
  opaqueMembers := #[]
  referenced := #[]
  scalarTy := RBMap.empty
  next := 0
  bound := []
  stack := []
  yulNames := RBMap.empty
  currentFile := ""

abbrev M := StateT Env MetaM

def mField (j : Json) (key : String) : M Json := liftM (field j key)
def mStr (j : Json) (m : M String := liftM (str j)) : M String := m
def mArr (j : Json) : M (Array Json) := liftM (arr j)
def mBool (j : Json) : M Bool := liftM (bool j)
def mNat (j : Json) : M Nat := liftM (flexNat j)
def mKind (j : Json) : M String := liftM (nodeKind j)
/-- Declaration id from a scalar or array `t_userDefinedValueType$_..._$<id>` `typeIdentifier`.
`solc` escapes `$` inside the identifier as `$$$`, so after `"t_userDefinedValueType$_"` the
first `"_$"`-delimited segment that parses as a `Nat` is the AST declaration id. -/
private def udvtDeclIdFromTypeIdentifier? (tid : String) : Option Nat :=
  if tid.startsWith "t_userDefinedValueType$_" || tid.startsWith "t_array$_" then
    match tid.splitOn "t_userDefinedValueType$_" with
    | _ :: after :: _ => (after.splitOn "_$").tail.findSome? String.toNat?
    | _ => none
  else none

def mType (j : Json) : M String := do
  let raw ← liftM (typeString j)
  let env ← get
  let tid? := (field? j "typeDescriptions").bind (optStr · "typeIdentifier")
  let byId? := tid?.bind udvtDeclIdFromTypeIdentifier? |>.bind env.userValueTypeById.find?
  if tid?.any (·.startsWith "t_userDefinedValueType$_") then
    if let some u := byId? then
      return u
  if let some u := env.userValueTypes.find? raw then
    return u
  let parts := raw.splitOn "["
  if let h :: t := parts then
    if !t.isEmpty then
      if let some u := byId? <|> env.userValueTypes.find? h then
        return String.intercalate "[" (u :: t)
  return raw

/-- `Contract.function` frames of the current inlining stack, root first. -/
def closureFrames (env : Env) : List String :=
  env.stack.reverse.map fun id =>
    let owner := env.funContract.find? id |>.getD "<free>"
    let name := (((env.funs.find? id).orElse (fun _ => env.modifiers.find? id)).orElse (fun _ => env.stateVars.find? id)).bind (fun fn => optStr fn "name") |>.getD s!"decl#{id}"
    s!"{owner}.{name}"

/-- The source file of `j`, with its 1-based line, column and a source excerpt
when its `src` range resolves in that file. -/
def nodeSite (env : Env) (j : Json) : String × Option (Nat × Nat × String) :=
  let file :=
    match (field? j "id").bind (fun id => id.getNat?.toOption) with
    | some id => env.nodeFile.find? id |>.getD env.currentFile
    | none => env.currentFile
  let located : Option (ByteArray × Nat × Nat) := do
    let bytes ← env.files.find? file
    let src ← (field? j "src").bind (fun s => s.getStr?.toOption)
    let pieces := src.splitOn ":"
    let start ← pieces[0]?.bind (·.toNat?)
    let size ← pieces[1]?.bind (·.toNat?)
    pure (bytes, start, size)
  match located with
  | none => (file, none)
  | some (bytes, start, size) =>
    let before := bytes.data.extract 0 (min start bytes.size)
    let (line, column) := before.foldl
      (fun (p : Nat × Nat) b => if b == 10 then (p.1 + 1, 1) else (p.1, p.2 + 1)) (1, 1)
    let excerptBytes : ByteArray :=
      ⟨bytes.data.extract start (min (start + size) (min bytes.size (start + 120)))⟩
    let excerpt := String.fromUTF8? excerptBytes |>.getD "<invalid UTF-8>"
    (file, some (line, column, excerpt))

/-- Every `referencedDeclaration` id below `j`. -/
partial def referencedDecls (j : Json) : Array Nat :=
  match j with
  | .obj kvs => kvs.foldl (init := #[]) fun acc k v =>
      let here := if k == "referencedDeclaration" then
        match v.getNat? with
        | .ok n => #[n]
        | .error _ => #[]
      else #[]
      acc ++ here ++ referencedDecls v
  | .arr xs => xs.foldl (fun acc x => acc ++ referencedDecls x) #[]
  | _ => #[]

/-- Every `VariableDeclaration` (id, name) below `j`. -/
partial def declaredVariables (j : Json) : Array (Nat × String) :=
  match j with
  | .obj kvs =>
      let here := if optStr j "nodeType" == some "VariableDeclaration" then
        match (field? j "id").bind (fun id => id.getNat?.toOption) with
        | some id => #[(id, optStr j "name" |>.getD "")]
        | none => #[]
      else #[]
      kvs.foldl (fun acc _ v => acc ++ declaredVariables v) here
  | .arr xs => xs.foldl (fun acc x => acc ++ declaredVariables x) #[]
  | _ => #[]

def failAt (j : Json) (why : String) : M α := do
  let env ← get
  let frames := closureFrames env
  let reason := why
  let why := s!"[solidity-import:unsupported] {why}\nclosure: {String.intercalate " -> " frames}"
  let (file, site) := nodeSite env j
  let some (line, column, excerpt) := site | throwError "{file}: {why}"
  let kind := (field? j "nodeType").bind (fun k => k.getStr?.toOption) |>.getD "node"
  if let some sink := env.unsupportedSink then
    sink.pending.set (some (s!"{file}:{line}:{column}: {kind}: {why}\n{excerpt}",
      { file, line, column, kind, reason, closure := frames }, referencedDecls j))
  throwError "{file}:{line}:{column}: {kind}: {why}\n{excerpt}"

/-- Reject the call `at_` to `fn`, which has no implementation. solc dispatches
an internal call to the most-derived override in the target's inheritance
chain, and only an abstract target can leave that override missing, so the
diagnostic names the call, the unimplemented declaration and the fix. -/
def failNoBody (fn at_ : Json) : M α := do
  let env ← get
  let some target := env.linearizedBases[0]? | failAt fn "function has no body"
  unless env.abstractContracts.contains target do failAt fn "function has no body"
  let targetName := env.contractNames.find? target |>.getD s!"contract#{target}"
  let name := optStr fn "name" |>.getD "<unnamed>"
  let owner := (field? fn "id").bind (fun id => id.getNat?.toOption)
    |>.bind env.funContract.find? |>.getD "<free>"
  let (file, site) := nodeSite env fn
  let declared := match site with
    | some (line, column, _) => s!"{file}:{line}:{column}"
    | none => file
  failAt at_ (s!"call to unimplemented virtual function {owner}.{name} (declared at {declared}): " ++
    s!"abstract target contract {targetName} does not implement it in its inheritance chain; " ++
    s!"import a concrete contract that overrides {name}")

/-- Record the failure `e` of the statement or root `at_` in `sink`. A `failAt`
failure keeps its own site; any other error is located at `at_`. The entry is
tagged as possibly consequential when it reads a declaration bound by a skipped
statement, or when `boundary` (a root-level failure) follows recorded skips. -/
def recordUnsupported (sink : UnsupportedSink) (at_ : Json) (e : Exception)
    (boundary : Bool := false) : M Unit := do
  let msg ← e.toMessageData.toString
  let pending ← sink.pending.get
  sink.pending.set none
  let env ← get
  let fallback : UnsupportedConstruct × Array Nat :=
    let (file, site) := nodeSite env at_
    let (line, column) := match site with
      | some (line, column, _) => (line, column)
      | none => (0, 0)
    let kind := optStr at_ "nodeType" |>.getD "node"
    ({ file, line, column, kind, reason := msg.replace "\n" " ", closure := closureFrames env }, #[])
  let (construct, refs) := match pending with
    | some (rendered, construct, refs) => if rendered == msg then (construct, refs) else fallback
    | none => fallback
  let refs := refs ++ referencedDecls at_
  let skipped ← sink.skippedDecls.get
  let used := (skipped.filter fun (id, _) => refs.contains id).map (·.2)
  let earlier ← sink.recorded.get
  let followOn :=
    if !used.isEmpty then s!"reads {String.intercalate ", " used.toList.eraseDups} bound by a skipped statement"
    else if boundary && !earlier.isEmpty then "root-level failure after an earlier skip"
    else ""
  sink.recorded.modify (·.push { construct with followOn })

/-- A statement-level recovery point. Without `collectUnsupported` this is `k`.
Under it, a failure of `k` is recorded, the `Env` is rolled back to its value
before `s` (`StateT`'s `tryCatch` discards the failed branch's state), the
declarations of `s` are remembered as skipped, and `fallback` is returned.
Interrupts and runtime limits are never caught. -/
def recoverAt (s : Json) (fallback : α) (k : M α) : M α := do
  let some sink := (← get).unsupportedSink | k
  try k catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    recordUnsupported sink s e
    sink.skippedDecls.modify (· ++ declaredVariables s)
    pure fallback

/-- Transitive closure of `fnId` under solc's `baseFunctions` relation,
    including `fnId` itself. Bounded by the number of indexed functions. -/
def baseFunctionClosure (env : Env) (fnId : Nat) : Array Nat := Id.run do
  let mut visited : Array Nat := #[fnId]
  let mut queue : List Nat := [fnId]
  for _ in [:env.funs.size + env.stateVars.size + 1] do
    match queue with
    | [] => break
    | curr :: rest =>
        queue := rest
        for b in env.funBases.find? curr |>.getD #[] do
          unless visited.contains b do
            visited := visited.push b
            queue := queue ++ [b]
  return visited

/-- True when `candId` and `targetId` belong to the same virtual override family
    (they share at least one declaration in their transitive `baseFunctions` closures). -/
def sameVirtualFamily (env : Env) (candId targetId : Nat) : Bool :=
  let candClosure := baseFunctionClosure env candId
  let targetClosure := baseFunctionClosure env targetId
  candClosure.any targetClosure.contains

/-- Resolve `targetFnId` across `searchContracts` (in C3 most-derived-first order),
    preferring the first implemented declaration in the same virtual family. -/
def resolveInContracts (env : Env) (searchContracts : List Nat) (targetFnId : Nat) : Option Nat := Id.run do
  for cid in searchContracts do
    for candId in env.contractFuns.find? cid |>.getD #[] do
      if sameVirtualFamily env candId targetFnId then
        if let some candFn := env.funs.find? candId then
          let implemented := (field? candFn "implemented").bind (fun v => v.getBool?.toOption) |>.getD true
          let hasBody := match field? candFn "body" with
            | some b => !b.isNull
            | none => false
          if implemented && hasBody then
            return some candId
  for cid in searchContracts do
    for candId in env.contractFuns.find? cid |>.getD #[] do
      if sameVirtualFamily env candId targetFnId then
        return some candId
  return none

/-- `super` continues in the target's C3 order after the contract defining the caller. -/
def resolveSuperFn? (env : Env) (caller? : Option Nat) (id : Nat) : Option Nat := do
  let cid ← caller?.bind env.funContractId.find?
  let idx ← env.linearizedBases.findIdx? (· == cid)
  resolveInContracts env (env.linearizedBases.extract (idx + 1) env.linearizedBases.size).toList id

/-- Follow the same dispatch as lowering when inspecting a call for effects. The caller
    is the body currently being inspected, not necessarily the top inlining frame. -/
def effectCallTarget? (env : Env) (seen : List Nat) (callee : Json) (id : Nat) : Option Nat :=
  if optStr callee "nodeType" == some "MemberAccess" then
    let base := (field? callee "expression").getD Json.null
    let ty := (field? base "typeDescriptions").bind (optStr · "typeString")
    if ty.any (·.startsWith "type(contract super ") then
      if optStr base "nodeType" == some "Identifier" && optStr base "name" == some "super" &&
          (field? base "referencedDeclaration").bind (·.getInt?.toOption) == some (-25) then
        resolveSuperFn? env (seen.head? <|> env.stack.head?) id
      else none
    else if ty.any (·.startsWith "type(contract ") then
      let baseCid := (field? base "referencedDeclaration").bind (·.getNat?.toOption)
      if optStr base "nodeType" == some "Identifier" &&
          baseCid.any env.linearizedBases.contains &&
          env.funContractId.find? id == baseCid then
        some id
      else none
    else some ((resolveInContracts env env.linearizedBases.toList id).getD id)
  else some ((resolveInContracts env env.linearizedBases.toList id).getD id)

def refInt (j : Json) : M Int := do
  let some declaration := field? j "referencedDeclaration"
    | failAt j "expression has no supported declaration reference"
  let i ← match declaration.getInt? with
    | .ok i => pure i
    | .error e => failAt j e
  match field? j "overloadedDeclarations" with
  | some over =>
      let xs ← mArr over
      if xs.size ≠ 0 then
        let env ← get
        let sameFamily ← if i ≥ 0 && env.funs.contains i.toNat then do
          let targetClosure := baseFunctionClosure env i.toNat
          let mut ok := true
          for x in xs do
            let xid ← mNat x
            let sharesOrigin := env.funs.contains xid &&
              (baseFunctionClosure env xid).any fun bx =>
                targetClosure.any fun bi =>
                  match env.funContractId.find? bx, env.funContractId.find? bi with
                  | some cx, some ci => cx == ci
                  | _, _ => false
            unless sameVirtualFamily env xid i.toNat || sharesOrigin do
              ok := false
          pure ok
        else
          pure false
        unless sameFamily do failAt j "ambiguous declaration"
  | none => pure ()
  pure i

def fresh : M String := do
  let env ← get
  let projected := env.mems.toList.flatMap fun (_, p) =>
    p.members.toList.map (fun (member, _) => s!"{p.param}_{member}")
  let reserved := env.sourceNames ++ projected ++ env.bound
  for _ in [:reserved.length + 1] do
    let n := (← get).next
    modify fun e => { e with next := e.next + 1 }
    let candidate := s!"_verity_slice_tmp_{n}"
    unless reserved.contains candidate do
      modify fun e => { e with bound := candidate :: e.bound }
      return candidate
  throwError "unable to allocate a hygienic slice binding"

def yulKeywords : List String :=
  ["let", "if", "switch", "case", "default", "for", "break", "continue", "leave",
   "function", "true", "false"]

/-- Binding for the Solidity local `name`: the source name itself when it is
free, so that proofs can refer to it, else `name_1`, `name_2`, ... Names that
the compiler reserves or Yul forbids fall back to `fresh`. -/
def freshFor (name : String) : M String := do
  if !(name.all (fun c => c.isAlphanum || c == '_')) || name.startsWith "__" || name.startsWith "_verity_slice_tmp" || name.startsWith "_verity_memret_" || name.startsWith "_verity_raw_storage" || name.startsWith "_verity_struct_" then return ← fresh
  let env ← get
  let projected := env.mems.toList.flatMap fun (_, p) =>
    p.members.toList.map (fun (member, _) => s!"{p.param}_{member}")
  let usable (candidate : String) : Bool :=
    !(env.bound.contains candidate || projected.contains candidate ||
      yulKeywords.contains candidate || (Verity.Core.Intrinsics.yulBuiltinArity? candidate).isSome)
  let mut chosen := none
  if usable name then chosen := some name
  else
    for k in [1:env.bound.length + 2] do
      let candidate := s!"{name}_{k}"
      if chosen.isNone && usable candidate && !env.sourceNames.contains candidate then
        chosen := some candidate
  let some binding := chosen | fresh
  modify fun e => { e with bound := binding :: e.bound }
  pure binding

/-- The pointer in member word `i` of a memory ABI root parameter. A root array
parameter (`rootArrayWord = some i`) has no struct in memory (solc's
`abi_decode_tuple` allocates none for the root tuple): its pointer is the
binding `AbiRootLowering.rootArray` leaves it in. -/
def MemParam.memoryMemberWord (mem : MemParam) (i : Nat) : Expr :=
  if mem.rootArrayWord == some i then
    .localVar (AbiRootLowering.memberArrayMemoryPointer mem.abiStem i)
  else .mload (.add (.localVar (mem.abiStem ++ "_memory")) (.literal (32*i)))

/-- Reserve every generated ABI name, not just the root prefix. `rootArray`
selects the names of `AbiRootLowering.rootArray` (a root `S[]` parameter). -/
def freshAbiStem (schema : List AbiSchema.Member) (inMemory : Bool)
    (rootArray : Bool := false) : M String := do
  let budget := (← get).sourceNames.length + (← get).bound.length + 1
  for _ in [:budget] do
    let stem ← fresh
    let names := if rootArray then (AbiRootLowering.rootArray stem 0 schema inMemory).names
      else (AbiRootLowering.root stem 0 0 schema inMemory).names
    let reserved := (← get).sourceNames ++ (← get).bound
    unless names.any reserved.contains do
      modify fun e => { e with bound := names ++ e.bound }
      return stem
  throwError "unable to allocate hygienic ABI bindings"

/-- A stem whose `AbiMemoryDecode.materialize` names are all unused. -/
def freshMemoryDecodeStem (schema : List AbiSchema.Member) : M String := do
  let budget := (← get).sourceNames.length + (← get).bound.length + 1
  for _ in [:budget] do
    let stem ← fresh
    let names := (AbiMemoryDecode.materialize (.literal 0) (.literal 0) stem schema).names
    let reserved := (← get).sourceNames ++ (← get).bound
    unless names.any reserved.contains do
      modify fun e => { e with bound := names ++ e.bound }
      return stem
  throwError "unable to allocate hygienic ABI decoding bindings"

def freshAbiElementStem (fields : List AbiSchema.ScalarField) : M String := do
  let budget := (← get).sourceNames.length + (← get).bound.length + 1
  for _ in [:budget] do
    let stem ← fresh
    let (_, names, _) := AbiRootLowering.materializeElementFromCalldata (.literal 0) stem fields
    let reserved := (← get).sourceNames ++ (← get).bound
    unless names.any reserved.contains do
      modify fun e => { e with bound := names ++ e.bound }
      return stem
  throwError "unable to allocate hygienic ABI element bindings"

partial def schemaHasBytesMember (schema : List AbiSchema.Member) : Bool :=
  schema.any fun
    | .bytesField _ false => true
    | .nestedStruct _ _ _ _ subSchema => schemaHasBytesMember subSchema
    | .dynamicStructArray _ fields => schemaHasBytesMember fields
    | _ => false

def convertStructCalldataToMemory (descriptor : MemParam) (at_ : Json) :
    M (Array Stmt × MemParam) := do
  if let some schema := descriptor.schema then
    -- The struct-member arrays of structs with `bytes` fields are read in place, never copied.
    if descriptor.rootArrayWord.isNone && AbiSchema.hasDynamicStructArrayMember schema then
      failAt at_ "memory copies of structs with arrays of structs with bytes members are outside this slice"
    let copyStem ← freshAbiStem schema true
    let mat := AbiRootLowering.materializeFromCalldata (descriptor.abiStem ++ "_calldata") copyStem schema
    modify fun e =>
      { e with encodingMemory := true,
               usedBytesMemberStruct := e.usedBytesMemberStruct || schemaHasBytesMember schema }
    return (mat.body.toArray,
      { descriptor with calldataLocation := false, abiStem := copyStem, originAbiStem := copyStem })
  if let some types := descriptor.staticTypes then
    let mut checks : Array Stmt := #[]
    for (ty, j) in types.zipIdx do
      let limit := match ty with
        | .uintN bits => if bits < 256 then some (2^bits) else none
        | .address => some (2^160)
        | .bool => some 2
        | _ => none
      if let some bound := limit then
        checks := checks.push (.ite
          (.lt (.calldataload (.add (.localVar descriptor.headBinding) (.literal (32*j)))) (.literal bound))
          [] [.revertEmpty])
      if let .intN bits := ty then
        if 0 < bits && bits < 256 && bits % 8 == 0 then
          let rawWord := Expr.calldataload (.add (.localVar descriptor.headBinding) (.literal (32*j)))
          checks := checks.push (.ite
            (.eq rawWord (.signextend (.literal (bits / 8 - 1)) rawWord))
            [] [.revertEmpty])
    let originStem ← fresh
    return (checks, { descriptor with calldataLocation := false, originAbiStem := originStem })
  failAt at_ "struct reference has no supported complete ABI schema"

def isAtom : Expr → Bool
  | .literal _ | .localVar _ | .param _ | .immutable _ | .blockTimestamp | .blockNumber
  | .caller | .contractAddress | .chainid | .selfBalance | .txOrigin | .baseFee | .gasPrice => true
  | _ => false

partial def targetAssignedIds (t : Json) : List Nat :=
  if optStr t "nodeType" == some "Identifier" then
    match (field? t "referencedDeclaration").bind (fun v => v.getNat?.toOption) with
    | some n => [n]
    | none => []
  else if optStr t "nodeType" == some "TupleExpression" then
    match (field? t "components").bind (fun c => c.getArr?.toOption) with
    | some cs => cs.toList.flatMap targetAssignedIds
    | none => []
  else []

partial def yulAssignedSrcs (j : Json) : List String :=
  match j with
  | .arr xs => xs.toList.flatMap yulAssignedSrcs
  | .obj o =>
      let own :=
        if optStr j "nodeType" == some "YulAssignment" then
          match (field? j "variableNames").bind (fun v => v.getArr?.toOption) with
          | some vars => vars.toList.filterMap (fun v => optStr v "src")
          | none => []
        else []
      o.foldl (fun acc _ v => acc ++ yulAssignedSrcs v) own
  | _ => []

def inlineAssemblyAssignedIds (j : Json) : List Nat :=
  let srcs := match field? j "AST" with
    | some ast => yulAssignedSrcs ast
    | none => []
  match (field? j "externalReferences").bind (fun v => v.getArr?.toOption) with
  | some refs =>
      refs.toList.filterMap fun ref =>
        match optStr ref "src", (field? ref "declaration").bind (fun d => d.getNat?.toOption) with
        | some s, some declId => if srcs.contains s then some declId else none
        | _, _ => none
  | none => []

def yulOnlyAssignsDecl (j : Json) (declId : Nat) : Bool :=
  let srcs := match field? j "AST" with
    | some ast => yulAssignedSrcs ast
    | none => []
  match (field? j "externalReferences").bind (fun v => v.getArr?.toOption) with
  | some refs =>
      refs.toList.all fun ref =>
        match optStr ref "src", (field? ref "declaration").bind (fun d => d.getNat?.toOption) with
        | some s, some d => d != declId || srcs.contains s
        | _, some d => d != declId
        | _, none => true
  | none => true

/-- Whether an inline assembly block below `j` names `<decl>.slot` for declaration `declId`. -/
partial def yulReferencesDeclSlot (j : Json) (declId : Nat) : Bool :=
  match j with
  | .arr xs => xs.any (yulReferencesDeclSlot · declId)
  | .obj o =>
      let own := optStr j "nodeType" == some "InlineAssembly" &&
        match (field? j "externalReferences").bind (fun v => v.getArr?.toOption) with
        | some refs => refs.any fun ref =>
            (field? ref "declaration").bind (fun d => d.getNat?.toOption) == some declId &&
            optStr ref "suffix" == some "slot"
        | none => false
      o.foldl (fun acc _ v => acc || yulReferencesDeclSlot v declId) own
  | _ => false

/-- Includes nested loop step writes; callers pass only the current loop body. -/
partial def bodyAssignedIds (j : Json) : List Nat :=
  match j with
  | .arr xs => xs.toList.flatMap bodyAssignedIds
  | .obj o =>
      let kind := optStr j "nodeType"
      let operator := optStr j "operator" |>.getD ""
      let target :=
        if kind == some "Assignment" then field? j "leftHandSide"
        else if kind == some "UnaryOperation" && ["++", "--", "delete"].contains operator then
          field? j "subExpression"
        else none
      let own := match target with
        | some t => targetAssignedIds t
        | none =>
            if kind == some "InlineAssembly" then inlineAssemblyAssignedIds j
            else []
      o.foldl (fun acc _ v => acc ++ bodyAssignedIds v) own
  | _ => []

/-- Like `bodyAssignedIds`, skipping any AST node whose `src` matches `skipSrc`. -/
partial def bodyAssignedIdsOutside (skipSrc : String) (j : Json) : List Nat :=
  match j with
  | .arr xs => xs.toList.flatMap (bodyAssignedIdsOutside skipSrc)
  | .obj o =>
      if optStr j "src" == some skipSrc then []
      else
        let kind := optStr j "nodeType"
        let operator := optStr j "operator" |>.getD ""
        let target :=
          if kind == some "Assignment" then field? j "leftHandSide"
          else if kind == some "UnaryOperation" && ["++", "--", "delete"].contains operator then
            field? j "subExpression"
          else none
        let own := match target with
          | some t => targetAssignedIds t
          | none =>
              if kind == some "InlineAssembly" then inlineAssemblyAssignedIds j
              else []
        o.foldl (fun acc _ v => acc ++ bodyAssignedIdsOutside skipSrc v) own
  | _ => []

/-- Whether any JSON node inside `j` has `src == targetSrc`. -/
private partial def jsonContainsSrc (targetSrc : String) : Json → Bool
  | .arr xs => xs.any (jsonContainsSrc targetSrc)
  | j@(.obj o) =>
      optStr j "src" == some targetSrc ||
        o.foldl (fun acc _ v => acc || jsonContainsSrc targetSrc v) false
  | _ => false

/-- Whether `j` contains a `VariableDeclaration` with `id == declId`. -/
private partial def jsonDeclaresId (declId : Nat) : Json → Bool
  | .arr xs => xs.any (jsonDeclaresId declId)
  | j@(.obj o) =>
      (optStr j "nodeType" == some "VariableDeclaration" &&
        ((field? j "id").bind (fun v => v.getNat?.toOption)) == some declId) ||
        o.foldl (fun acc _ v => acc || jsonDeclaresId declId v) false
  | _ => false

/-- Whether the `InlineAssembly` node at `asmSrc` is enclosed inside a loop (`ForStatement`,
`WhileStatement`, `DoWhileStatement`) in `j` that does not also enclose the declaration of
`declId`. Used to reject in-place Yul mutation of a loop-outer `signature.length` local (#2920). -/
partial def asmInsideLoopOutsideDecl (asmSrc : String) (declId : Nat) : Json → Bool
  | .arr xs => xs.any (asmInsideLoopOutsideDecl asmSrc declId)
  | j@(.obj o) =>
      let isLoop := match optStr j "nodeType" with
        | some "ForStatement" | some "WhileStatement" | some "DoWhileStatement" => true
        | _ => false
      (isLoop && jsonContainsSrc asmSrc j && !jsonDeclaresId declId j) ||
        o.foldl (fun acc _ v => acc || asmInsideLoopOutsideDecl asmSrc declId v) false
  | _ => false

def isCompoundAssignOp (operator : String) : Bool :=
  ["+=", "-=", "*=", "<<=", ">>=", "&=", "|=", "^=", "/=", "%="].contains operator

/-- Declarations modified by compound assignment (`+=`, `-=`, `*=`, `<<=`, `>>=`, `&=`, `|=`, `^=`, `/=`, `%=`), `++`/`--`, or Yul assignment in `j`. -/
partial def bodyCompoundAssignedIds (j : Json) : List Nat :=
  match j with
  | .arr xs => xs.toList.flatMap bodyCompoundAssignedIds
  | .obj o =>
      let kind := optStr j "nodeType"
      let operator := optStr j "operator" |>.getD ""
      let target :=
        if kind == some "Assignment" && isCompoundAssignOp operator then
          field? j "leftHandSide"
        else if kind == some "UnaryOperation" && ["++", "--"].contains operator then
          field? j "subExpression"
        else none
      let own := match target with
        | some t => targetAssignedIds t
        | none =>
            if kind == some "InlineAssembly" then inlineAssemblyAssignedIds j
            else []
      o.foldl (fun acc _ v => acc ++ bodyCompoundAssignedIds v) own
  | _ => []

/-- Declarations modified by direct `=` assignment in `j`. -/
partial def bodyDirectAssignedIds (j : Json) : List Nat :=
  match j with
  | .arr xs => xs.toList.flatMap bodyDirectAssignedIds
  | .obj o =>
      let kind := optStr j "nodeType"
      let operator := optStr j "operator" |>.getD ""
      let target :=
        if kind == some "Assignment" && operator == "=" then
          field? j "leftHandSide"
        else none
      let own := match target with
        | some t => targetAssignedIds t
        | none => []
      o.foldl (fun acc _ v => acc ++ bodyDirectAssignedIds v) own
  | _ => []

mutual
  partial def jsonHasCustomRevert (env : Env) (seen : List Nat) (j : Json) : Bool :=
    match j with
    | .arr xs => xs.any (jsonHasCustomRevert env seen)
    | .obj o =>
        let kind := optStr j "nodeType"
        let own :=
          if kind == some "RevertStatement" then true
          else if kind == some "YulFunctionCall" then
            let fname := optStr (field? j "functionName" |>.getD Json.null) "name"
            fname == some "revert" || fname == some "invalid"
          else if kind == some "FunctionCall" && optStr j "kind" == some "functionCall" then
            let callee := field? j "expression" |>.getD Json.null
            match (field? callee "referencedDeclaration").bind (fun v => v.getInt?.toOption) with
            | some (-18) | some (-19) | some (-20) | some (-3) => true
            | some id =>
                if id >= 0 then
                  match effectCallTarget? env seen callee id.toNat with
                  | some targetId => fnHasCustomRevert env targetId seen
                  | none => true
                else false
            | none => false
          else if kind == some "BinaryOperation" || kind == some "UnaryOperation" then
            match (field? j "function").bind (fun v => v.getNat?.toOption) with
            | some natId =>
                let targetId := resolveInContracts env env.linearizedBases.toList natId |>.getD natId
                fnHasCustomRevert env targetId seen
            | none => false
          else false
        o.foldl (fun found _ child => found || jsonHasCustomRevert env seen child) own
    | _ => false

  partial def fnHasCustomRevert (env : Env) (fnId : Nat) (seen : List Nat := []) : Bool :=
    if seen.contains fnId then true
    else
      match env.funs.find? fnId with
      | none => true
      | some fn =>
          let isPureOrView := [some "pure", some "view"].contains (optStr fn "stateMutability")
          let noMods := ((field? fn "modifiers").bind (fun m => m.getArr?.toOption)).map (·.isEmpty) == some true
          let hasBody := (field? fn "implemented").bind (fun v => v.getBool?.toOption) |>.getD true
          match (field? fn "body").filter (!·.isNull) with
          | none => true
          | some body =>
              !isPureOrView || !noMods || !hasBody || jsonHasCustomRevert env (fnId :: seen) body
end

def isOrderIndependentSibling : Expr → Bool
  | .literal _ | .param _ | .immutable _ | .blockTimestamp | .blockNumber
  | .caller | .contractAddress | .chainid | .selfBalance | .txOrigin | .baseFee | .gasPrice => true
  | _ => false

partial def evalConstExpr? (env : RBMap String Nat compare) : Expr → Option Nat
  | .literal n => if n < 2 ^ 256 then some n else none
  | .localVar name => env.find? name
  | .shl shift val => do
      let s ← evalConstExpr? env shift
      let v ← evalConstExpr? env val
      pure (if s >= 256 then 0 else (v * 2 ^ s) % (2 ^ 256))
  | .shr shift val => do
      let s ← evalConstExpr? env shift
      let v ← evalConstExpr? env val
      pure (if s >= 256 then 0 else v / (2 ^ s))
  | .bitOr a b => do
      let va ← evalConstExpr? env a
      let vb ← evalConstExpr? env b
      pure (Nat.lor va vb)
  | .bitAnd a b => do
      let va ← evalConstExpr? env a
      let vb ← evalConstExpr? env b
      pure (Nat.land va vb)
  | .bitXor a b => do
      let va ← evalConstExpr? env a
      let vb ← evalConstExpr? env b
      pure (Nat.xor va vb)
  | .bitNot a => do
      let va ← evalConstExpr? env a
      pure ((2 ^ 256 - 1) - va)
  | _ => none

def evalConstVal? (v : Val) : Option Nat := Id.run do
  let mut env : RBMap String Nat compare := RBMap.empty
  for stmt in v.pre do
    match stmt with
    | .letVar name rhs =>
        let some val := evalConstExpr? env rhs | return none
        env := env.insert name val
    | _ => return none
  evalConstExpr? env v.expr

def isStorageKeyCaptureExpr : Expr → Bool
  | .storage _
  | .logicalNot (.logicalNot (.storage _))
  | .structMember _ _ _
  | .logicalNot (.logicalNot (.structMember _ _ _))
  | .structMember2 _ _ _ _
  | .logicalNot (.logicalNot (.structMember2 _ _ _ _))
  | .bitAnd (.storage _) (.literal _)
  | .bitAnd (.structMember _ _ _) (.literal _)
  | .bitAnd (.structMember2 _ _ _ _) (.literal _)
  | .bitAnd (.localVar _) (.literal _)
  | .signextend (.literal _) (.localVar _)
  | .logicalNot (.logicalNot (.localVar _)) => true
  | _ => false

def isStorageKeyCaptureStmt : Stmt → Bool
  | .letVar _ e => isStorageKeyCaptureExpr e
  | _ => false

/-- Expressions allowed inside a member-write key prelude: pure scalar arithmetic,
bitwise/shift/mask/cast, comparison/logical, environment builtins, locals/parameters,
and existing storage-key capture expressions (no memory reads/writes, no calls, no
storage-array reads). -/
def isPureKeyPreludeExpr : Expr → Bool
  | .literal _
  | .param _
  | .localVar _
  | .immutable _
  | .caller
  | .contractAddress
  | .blockTimestamp
  | .blockNumber
  | .chainid
  | .txOrigin
  | .baseFee
  | .gasPrice
  | .msgValue
  | .selfBalance => true
  | .bitNot a | .logicalNot a => isPureKeyPreludeExpr a
  | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b | .mod a b | .smod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b
  | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .lt a b | .gt a b | .le a b | .ge a b | .slt a b | .sgt a b
  | .logicalAnd a b | .logicalOr a b =>
      isPureKeyPreludeExpr a && isPureKeyPreludeExpr b
  | .ite c t f =>
      isPureKeyPreludeExpr c && isPureKeyPreludeExpr t && isPureKeyPreludeExpr f
  | e => isStorageKeyCaptureExpr e

/-- Expressions that keep their value for the whole frame: literals, parameters, immutables and
fixed transaction context under pure operators. A mapping key of this form may be read after the
right-hand side of an assignment, so it needs no capture. Storage reads, writable locals and
`selfbalance` are excluded: the right-hand side can change them. -/
def isFrameConstantKeyExpr : Expr → Bool
  | .literal _
  | .param _
  | .immutable _
  | .caller
  | .contractAddress
  | .blockTimestamp
  | .blockNumber
  | .chainid
  | .txOrigin
  | .baseFee
  | .gasPrice
  | .msgValue => true
  | .bitNot a | .logicalNot a => isFrameConstantKeyExpr a
  | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b | .mod a b | .smod a b
  | .bitAnd a b | .bitOr a b | .bitXor a b
  | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .lt a b | .gt a b | .le a b | .ge a b | .slt a b | .sgt a b
  | .logicalAnd a b | .logicalOr a b =>
      isFrameConstantKeyExpr a && isFrameConstantKeyExpr b
  | _ => false

mutual
def isSafeMemberWriteKeyPreludeStmt (defined : List String) : Stmt → Option (List String)
  | .letVar name e =>
      if isPureKeyPreludeExpr e then some (name :: defined) else none
  | .assignVar name e =>
      if defined.contains name && isPureKeyPreludeExpr e then some defined else none
  | .panic .arithmeticOverflow | .panic .divisionByZero => some defined
  | .panicCode (.literal 0x11) | .panicCode (.literal 0x12) => some defined
  | .ite cond yes no =>
      if isPureKeyPreludeExpr cond &&
          (isSafeMemberWriteKeyPreludeList defined yes).isSome &&
          (isSafeMemberWriteKeyPreludeList defined no).isSome then
        some defined
      else
        none
  | _ => none

def isSafeMemberWriteKeyPreludeList (defined : List String) : List Stmt → Option (List String)
  | [] => some defined
  | s :: rest =>
      match isSafeMemberWriteKeyPreludeStmt defined s with
      | some defined' => isSafeMemberWriteKeyPreludeList defined' rest
      | none => none
end

/-- Whether `pre` is a safe member-write key prelude: only pure bindings, assignments
to prelude-local temporaries, and arithmetic/division-by-zero panic guards (`0x11`/`0x12`). -/
def isSafeMemberWriteKeyPrelude (pre : Array Stmt) : Bool :=
  (isSafeMemberWriteKeyPreludeList [] pre.toList).isSome

partial def assignmentIn (j : Json) : Bool :=
  match j with
  | .arr xs => xs.any assignmentIn
  | .obj o =>
      let kind := optStr j "nodeType"
      let op := optStr j "operator" |>.getD ""
      let own := kind == some "Assignment" ||
        (kind == some "UnaryOperation" && ["++", "--", "delete"].contains op)
      o.foldl (fun found _ child => found || assignmentIn child) own
  | _ => false

def atom (v : Val) : M Val := do
  if v.pre.isEmpty && isAtom v.expr then
    pure v
  else
    let n ← fresh
    pure { pre := v.pre.push (.letVar n v.expr), expr := .localVar n }

/-- Whether `expr` may evaluate to the executing contract's address: it mentions
`address(this)` (`Expr.contractAddress`) or a binding recorded by
`noteSelfAddress`. An over-approximation: any mention counts. -/
def mayBeSelfAddress (expr : Expr) : M Bool := do
  let bindings := (← get).selfAddressBindings
  return expr.anyDeep fun
    | .contractAddress => true
    | .localVar name => bindings.contains name
    | _ => false

/-- Record that `binding` may hold the executing contract's address when `value` may. -/
def noteSelfAddress (binding : String) (value : Expr) : M Unit := do
  if ← mayBeSelfAddress value then
    modify fun e =>
      if e.selfAddressBindings.contains binding then e
      else { e with selfAddressBindings := e.selfAddressBindings.push binding }

/-- The `letVar` / `assignVar` bindings of `statement` and of its nested bodies
(branches, loops, unsafe blocks, match arms), in order. -/
partial def stmtBindings : Stmt → List (String × Expr)
  | .letVar binding value => [(binding, value)]
  | .assignVar binding value => [(binding, value)]
  | .ite _ yes no => yes.flatMap stmtBindings ++ no.flatMap stmtBindings
  | .forEach _ _ body => body.flatMap stmtBindings
  | .forEachSetBit _ _ body => body.flatMap stmtBindings
  | .forEachWhile _ _ _ body => body.flatMap stmtBindings
  | .unsafeBlock _ body => body.flatMap stmtBindings
  | .matchAdt _ _ branches => branches.flatMap fun (_, _, body) => body.flatMap stmtBindings
  | _ => []

/-- Record the self-address bindings that the statements `pre` introduce, including
assignments nested in branches (a conditional's or an inlined helper's result
binding). Iterated to a fixpoint, so the order of a chain does not matter. -/
def noteSelfAddressStmts (pre : Array Stmt) : M Unit := do
  let bindings := pre.toList.flatMap stmtBindings
  for _ in [0:bindings.length + 1] do
    let before := (← get).selfAddressBindings.size
    for (binding, value) in bindings do
      noteSelfAddress binding value
    if (← get).selfAddressBindings.size == before then return

/-- The lowered account operand of a code read (`code.length`, `code`, `codehash`),
recorded with the node and message of its rejection: once the root is lowered,
`checkCodeReadTargets` rejects it when it may be the executing contract, whose code
differs between the source and compiled routes and is not modeled. A literal
`address(this)` operand is rejected before lowering with its own message. -/
def lowerCodeReadTarget (lowered : Val) (node : Json) (message : String) : M Val := do
  let target ← atom lowered
  let env ← get
  let site : CodeReadSite :=
    { operand := target.expr, node, message, file := env.currentFile, stack := env.stack }
  modify fun e => { e with codeReadSites := e.codeReadSites.push site }
  return target

/-- Run `act` with `currentFile` and `stack` temporarily set to `(file, stack)`. -/
def withSavedSite {α : Type} (file : String) (stack : List Nat) (act : M α) : M α := do
  let savedFile := (← get).currentFile
  let savedStack := (← get).stack
  modify fun e => { e with currentFile := file, stack := stack }
  try
    act
  finally
    modify fun e => { e with currentFile := savedFile, stack := savedStack }

/-- Recheck every code-read operand of a lowered root `body`. A local may hold the
executing contract's address when any binding statement of the body (a declaration,
an assignment, a tuple component, a conditional's or inlined helper's result, an
inline-assembly assignment, at any nesting depth, including later in a loop body)
gives it a value that mentions `address(this)` or another such local; the marks are
computed to a fixpoint over the whole body, so statement order does not matter.
Values read back from storage, calldata or memory are not tracked; that case is a
documented trust assumption. -/
def checkCodeReadTargets (body : Array Stmt) : M Unit := do
  noteSelfAddressStmts body
  for site in (← get).codeReadSites do
    let operand := site.operand
    let node := site.node
    let message := site.message
    withSavedSite site.file site.stack do
    if ← mayBeSelfAddress operand then failAt node message
  -- A code hash read after a call or `create2` may observe an account the call created or
  -- funded, which the model's account world does not track.
  let (_, late) := codeHashesAfterChange false body.toList
  for (result, node) in (← get).codeHashSites do
    if late.contains result then
      failAt node "code hash read after an external call or create2 is unsupported"

/-- The cleaned word an inline-assembly assignment stores into an `address`
local whose right-hand side may be dirty: `and(w, 2^160 - 1)` (`cleanup_t_address`).
Under via-IR, solc keeps the dirty word on the stack and applies exactly this cleanup at
every Solidity-level use (comparisons, conversions, ABI encoding, storage writes, events),
so the cleaned binding is observationally equal there; only a later raw Yul read could see
the difference, and `checkYulCleanedNarrowReads` rejects those. Legacy codegen carries dirty
bits through conversions, so the importer admits this only under via-IR. (`bool` locals
retain the raw stack word on the #2912 consumer-cleaning path under both pipelines.)
`none` for every other type. -/
def cleanYulNarrowWord? (scalarType : ParamType) (word : Expr) : Option Expr :=
  match scalarType with
  | .address => some (.bitAnd word (.literal (2 ^ 160 - 1)))
  | _ => none

/-- The cleaned word is `some` exactly for `address`. -/
theorem cleanYulNarrowWord?_isSome_iff (p : ParamType) (word : Expr) :
    (cleanYulNarrowWord? p word).isSome = true ↔ p = .address := by
  cases p <;> simp [cleanYulNarrowWord?]

/-- Reject every raw Yul read of a binding that may hold a word cleaned by
`cleanYulNarrowWord?`: the binding itself or any binding whose value (a copy, an
inlined helper parameter, a conditional result, at any nesting depth, including later
in a loop body) mentions such a binding, computed to a fixpoint over the whole lowered
root `body`, so statement order does not matter. solc would expose the dirty word to
such a read; the model holds the cleaned one. -/
def checkYulCleanedNarrowReads (body : Array Stmt) : M Unit := do
  let cleaned := (← get).yulCleanedNarrowBindings
  if cleaned.isEmpty then return
  let bindings := body.toList.flatMap stmtBindings
  let mentions (marked : Array String) (value : Expr) : Bool :=
    value.anyDeep fun
      | .localVar name => marked.contains name
      | _ => false
  let mut marked := cleaned
  for _ in [0:bindings.length + 1] do
    let before := marked.size
    for (binding, value) in bindings do
      if !marked.contains binding && mentions marked value then
        marked := marked.push binding
    if marked.size == before then break
  for (binding, node) in (← get).yulBindingReadSites do
    if marked.contains binding then
      failAt node "Yul read of a narrow local assigned a possibly dirty word in Yul is unsupported"

/-- Whether a pointer expression `expr` mentions a binding in `bindings` (directly or
through pointer arithmetic, never through a memory load or hash). -/
def exprMentionsBinding (bindings : Array String) : Expr → Bool
  | .localVar name => bindings.contains name
  | .add left right | .sub left right =>
      exprMentionsBinding bindings left || exprMentionsBinding bindings right
  | _ => false

def exprBindingVars : Expr → List String
  | .localVar name => [name]
  | .add left right | .sub left right => exprBindingVars left ++ exprBindingVars right
  | _ => []

/-- Record symmetric pointer aliasing across `(binding, value)` for unheadered byte-buffer data. -/
def noteUnheaderedByteData (binding : String) (value : Expr) : M Unit := do
  if exprMentionsBinding (← get).unheaderedByteDataBindings value then
    modify fun e =>
      if e.unheaderedByteDataBindings.contains binding then e
      else { e with unheaderedByteDataBindings := e.unheaderedByteDataBindings.push binding }
  if (← get).unheaderedByteDataBindings.contains binding then
    for v in exprBindingVars value do
      modify fun e =>
        if e.unheaderedByteDataBindings.contains v then e
        else { e with unheaderedByteDataBindings := e.unheaderedByteDataBindings.push v }

/-- Propagate unheadered byte-buffer local pointers across all `letVar`/`assignVar` bindings
in `pre` to a fixpoint over the whole lowered root body. -/
def noteUnheaderedByteDataStmts (pre : Array Stmt) : M Unit := do
  let bindings := pre.toList.flatMap stmtBindings ++ (← get).unheaderedCopyEdges.toList
  for _ in [0:bindings.length + 1] do
    let before := (← get).unheaderedByteDataBindings.size
    for (binding, value) in bindings do
      noteUnheaderedByteData binding value
    if (← get).unheaderedByteDataBindings.size == before then return

/-- Reject `bytes` struct member stores whose buffer originates from an unheadered
`bytes memory` local (such as self-`delegatecall` returndata or an initcode template),
even when passed through local aliases, reassignments, conditionals, or helpers. -/
def checkBytesStructUnheaderedAliases (body : Array Stmt) : M Unit := do
  if (← get).unheaderedByteDataBindings.isEmpty || (← get).bytesStructStoredSites.isEmpty then
    return
  noteUnheaderedByteDataStmts body
  let env1 ← get
  if !env1.bytesStructLoadedPtrs.isEmpty then
    let storedTainted := env1.bytesStructStoredSites.any fun (storedExpr, _, _, _) =>
      exprMentionsBinding env1.unheaderedByteDataBindings storedExpr
    let loadedTainted := env1.bytesStructLoadedPtrs.any fun p =>
      env1.unheaderedByteDataBindings.contains p
    if storedTainted || loadedTainted then
      let mut tainted := env1.unheaderedByteDataBindings
      for p in env1.bytesStructLoadedPtrs do
        unless tainted.contains p do tainted := tainted.push p
      for (storedExpr, _, _, _) in env1.bytesStructStoredSites do
        for v in exprBindingVars storedExpr do
          unless tainted.contains v do tainted := tainted.push v
      modify fun e => { e with unheaderedByteDataBindings := tainted }
      noteUnheaderedByteDataStmts body
  for (storedExpr, node, file, stack) in (← get).bytesStructStoredSites do
    if exprMentionsBinding (← get).unheaderedByteDataBindings storedExpr then
      let savedFile := (← get).currentFile
      let savedStack := (← get).stack
      modify fun e => { e with currentFile := file, stack := stack }
      try
        failAt node "unheadered byte buffer local cannot alias a bytes struct member"
      finally
        modify fun e => { e with currentFile := savedFile, stack := savedStack }

/-- Record that `binding` may alias an unpadded byte-buffer data pointer when `value` may. -/
def noteUnpaddedByteData (binding : String) (value : Expr) : M Unit := do
  if exprMentionsBinding (← get).unpaddedByteDataBindings value then
    modify fun e =>
      if e.unpaddedByteDataBindings.contains binding then e
      else { e with unpaddedByteDataBindings := e.unpaddedByteDataBindings.push binding }

/-- Propagate unpadded byte-buffer data pointers across all `letVar`/`assignVar` bindings
in `pre` to a fixpoint over the whole lowered root body. -/
def noteUnpaddedByteDataStmts (pre : Array Stmt) : M Unit := do
  let bindings := pre.toList.flatMap stmtBindings
  for _ in [0:bindings.length + 1] do
    let before := (← get).unpaddedByteDataBindings.size
    for (binding, value) in bindings do
      noteUnpaddedByteData binding value
    if (← get).unpaddedByteDataBindings.size == before then return

/-- Record that `binding` may alias a `0x60` zero-slot empty byte buffer or struct bytes member. -/
def noteZeroSlotByteData (binding : String) (value : Expr) : M Unit := do
  if exprMentionsBinding (← get).zeroSlotByteDataBindings value then
    modify fun e =>
      if e.zeroSlotByteDataBindings.contains binding then e
      else { e with zeroSlotByteDataBindings := e.zeroSlotByteDataBindings.push binding }

/-- Propagate `0x60`-default and struct-loaded byte-buffer pointers across all bindings in `pre`. -/
def noteZeroSlotByteDataStmts (pre : Array Stmt) : M Unit := do
  let bindings := pre.toList.flatMap stmtBindings
  for _ in [0:bindings.length + 1] do
    let before := (← get).zeroSlotByteDataBindings.size
    for (binding, value) in bindings do
      noteZeroSlotByteData binding value
    if (← get).zeroSlotByteDataBindings.size == before then return

/-- Reject inline assembly in a closure that allocates or decodes a `bytes`-member memory struct. -/
def checkBytesStructInlineAssembly : M Unit := do
  if !(← get).usedBytesMemberStruct then return
  if let some (asmNode, file, stack) := (← get).firstInlineAssembly then
    let savedFile := (← get).currentFile
    let savedStack := (← get).stack
    modify fun e => { e with currentFile := file, stack := stack }
    try
      failAt asmNode "inline assembly in a closure that uses a bytes-member memory struct is outside this slice"
    finally
      modify fun e => { e with currentFile := savedFile, stack := savedStack }

/-- Reject inline-assembly word loads (`mload(add(buf, 0x20))`, etc.) whose buffer pointer
may alias low-level `staticcall` return data or a `0x60` zero-slot default / struct bytes member:
empty return data or `0x60` defaults point `add(buf, 0x20)` at `0x80` (unrelated heap or
`--via-ir` `memoryguard` spill space), and partial-word return data leaves trailing bytes untouched. -/
def checkYulByteWordLoads (body : Array Stmt) : M Unit := do
  if (← get).yulByteWordLoadSites.isEmpty then
    return
  if !(← get).unpaddedByteDataBindings.isEmpty then
    noteUnpaddedByteDataStmts body
    let env1 ← get
    if !env1.bytesStructLoadedPtrs.isEmpty &&
        env1.bytesStructStoredSites.any (fun (storedExpr, _, _, _) =>
          exprMentionsBinding env1.unpaddedByteDataBindings storedExpr) then
      modify fun e =>
        { e with unpaddedByteDataBindings :=
                   e.bytesStructLoadedPtrs.foldl
                     (fun acc b => if acc.contains b then acc else acc.push b)
                     e.unpaddedByteDataBindings }
      noteUnpaddedByteDataStmts body
    for (pointer, node, file, stack) in (← get).yulByteWordLoadSites do
      if exprMentionsBinding (← get).unpaddedByteDataBindings pointer then
        let savedFile := (← get).currentFile
        let savedStack := (← get).stack
        modify fun e => { e with currentFile := file, stack := stack }
        try
          failAt node "Yul word load from low-level staticcall return data is outside this slice"
        finally
          modify fun e => { e with currentFile := savedFile, stack := savedStack }
  if !(← get).zeroSlotByteDataBindings.isEmpty || !(← get).bytesStructLoadedPtrs.isEmpty then
    modify fun e =>
      { e with zeroSlotByteDataBindings :=
                 e.bytesStructLoadedPtrs.foldl
                   (fun acc b => if acc.contains b then acc else acc.push b)
                   e.zeroSlotByteDataBindings }
    noteZeroSlotByteDataStmts body
    for (pointer, node, file, stack) in (← get).yulByteWordLoadSites do
      if exprMentionsBinding (← get).zeroSlotByteDataBindings pointer then
        let savedFile := (← get).currentFile
        let savedStack := (← get).stack
        modify fun e => { e with currentFile := file, stack := stack }
        try
          failAt node "Yul word load from a default-empty or struct bytes buffer is outside this slice"
        finally
          modify fun e => { e with currentFile := savedFile, stack := savedStack }

/-- Reject linked library `bytes memory` copy-in/copy-out sites and memory-backed
byte-index reads (`b[i]`) whose source/base pointer may alias a 32-byte `ShortStrings`
assembly allocation (`shortStringPtrVars`). -/
def checkLinkedBytesShortStringCopies (body : Array Stmt) : M Unit := do
  if (← get).shortStringPtrVars.isEmpty || (← get).linkedBytesCopySites.isEmpty then
    return
  let bindings := body.toList.flatMap stmtBindings ++ (← get).unheaderedCopyEdges.toList
  let mut tainted := (← get).shortStringPtrVars
  for _ in [0:bindings.length + 1] do
    let before := tainted.size
    for (binding, value) in bindings do
      if !tainted.contains binding && exprMentionsBinding tainted value then
        tainted := tainted.push binding
    if tainted.size == before then break
  for (pointer, node, file, stack, isLinkedCopy) in (← get).linkedBytesCopySites do
    if exprMentionsBinding tainted pointer then
      let savedFile := (← get).currentFile
      let savedStack := (← get).stack
      modify fun e => { e with currentFile := file, stack := stack }
      try
        let msg := if isLinkedCopy then
          "ShortStrings assembly-allocated buffer passed to or returned from a linked library call is outside this slice"
        else
          "byte index access on a ShortStrings assembly-allocated buffer is outside this slice"
        failAt node msg
      finally
        modify fun e => { e with currentFile := savedFile, stack := savedStack }

/-- Reject inline-assembly word loads (`mload(add(buf, 0x20))`, etc.) whose buffer pointer
may alias a linked library `bytes memory` return (empty returns point at `0x60` in `solc`). -/
def checkLinkedReturnByteWordLoads (body : Array Stmt) : M Unit := do
  if (← get).linkedReturnByteDataBindings.isEmpty || (← get).yulByteWordLoadSites.isEmpty then
    return
  let bindings := body.toList.flatMap stmtBindings
  let mut tainted := (← get).linkedReturnByteDataBindings
  for _ in [0:bindings.length + 1] do
    let before := tainted.size
    for (binding, value) in bindings do
      if !tainted.contains binding && exprMentionsBinding tainted value then
        tainted := tainted.push binding
    if tainted.size == before then break
  for (pointer, node, file, stack) in (← get).yulByteWordLoadSites do
    if exprMentionsBinding tainted pointer then
      let savedFile := (← get).currentFile
      let savedStack := (← get).stack
      modify fun e => { e with currentFile := file, stack := stack }
      try
        failAt node "Yul word load from linked library bytes return is outside this slice"
      finally
        modify fun e => { e with currentFile := savedFile, stack := savedStack }

/-- Alignment or full-width mask that preserves an arena pointer `≥ 0x80` modulo 32 bytes:
`not(k)` with `k < 32` (such as `not(1)` or `not(0x1f)`) or its constant-folded 256-bit literal
`2^256 - 1 - k` (including `2^256 - 1`). Narrow `< 256`-bit truncation masks are excluded so
high bits cannot wrap modulo `2^b` into `[0x00, 0x80)`. -/
def isArenaAlignMask : Expr → Bool
  | .bitNot (.literal k) => k < 32
  | .literal m => m ≥ 2 ^ 256 - 32 && m < 2 ^ 256
  | _ => false

/-- Maximum downward rounding `k < 32` of an alignment mask `not(k)` / `2^256 - 1 - k`
    (using `x - (x &&& ~~~k) == (x &&& k) ≤ k`). -/
private def alignMaskModulus? : Expr → Option Nat
  | .bitNot (.literal k) => if k < 32 then some k else none
  | .literal m => if m ≥ 2 ^ 256 - 32 && m < 2 ^ 256 then some (2 ^ 256 - 1 - m) else none
  | _ => none

/-- Preliminary structural check at Yul lowering time before whole-root `arenaBindings` exist. -/
def exprCouldBeArenaPtrAux : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .mload (.literal 64) => true
  | fuel + 1, .mload addr => exprCouldBeArenaPtrAux fuel addr
  | _ + 1, .localVar _ => true
  | fuel + 1, .add a b => exprCouldBeArenaPtrAux fuel a || exprCouldBeArenaPtrAux fuel b
  | fuel + 1, .bitAnd a b =>
      (exprCouldBeArenaPtrAux fuel a && isArenaAlignMask b) ||
      (isArenaAlignMask a && exprCouldBeArenaPtrAux fuel b)
  | fuel + 1, .bitOr a b => exprCouldBeArenaPtrAux fuel a || exprCouldBeArenaPtrAux fuel b
  | fuel + 1, .shl (.literal k) (.shr (.literal k') inner) =>
      k == k' && 1 ≤ k && k ≤ 5 && exprCouldBeArenaPtrAux fuel inner
  | fuel + 1, .ite _ yes no => exprCouldBeArenaPtrAux fuel yes || exprCouldBeArenaPtrAux fuel no
  | _ + 1, _ => false

def exprCouldBeArenaPtr (e : Expr) : Bool :=
  exprCouldBeArenaPtrAux 256 e

/-- Whole-root arena pointer predicate parameterized by verified `arenaBindings`. Non-`0x40`
`mload` expressions are only admitted when hoisted to a `letVar` binding whose memory slot is
independently proved to hold a clean seeded arena pointer. -/
def exprIsArenaPtrAux (arenaBindings : Array String) : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .mload (.literal 64) => true
  | _ + 1, .mload _ => false
  | _ + 1, .localVar name => arenaBindings.contains name
  | fuel + 1, .add a b =>
      exprIsArenaPtrAux arenaBindings fuel a || exprIsArenaPtrAux arenaBindings fuel b
  | fuel + 1, .bitAnd a b =>
      (exprIsArenaPtrAux arenaBindings fuel a && isArenaAlignMask b) ||
      (isArenaAlignMask a && exprIsArenaPtrAux arenaBindings fuel b)
  | fuel + 1, .bitOr a b =>
      exprIsArenaPtrAux arenaBindings fuel a || exprIsArenaPtrAux arenaBindings fuel b
  | fuel + 1, .shl (.literal k) (.shr (.literal k') inner) =>
      k == k' && 1 ≤ k && k ≤ 5 && exprIsArenaPtrAux arenaBindings fuel inner
  | fuel + 1, .ite _ yes no =>
      exprIsArenaPtrAux arenaBindings fuel yes && exprIsArenaPtrAux arenaBindings fuel no
  | _ + 1, _ => false

def exprIsArenaPtr (arenaBindings : Array String) (e : Expr) : Bool :=
  exprIsArenaPtrAux arenaBindings 256 e

private abbrev ArenaSlot := String × Option Nat

private def mergeStringArrays (a b : Array String) : Array String :=
  b.foldl (fun acc x => if acc.contains x then acc else acc.push x) a

private def mergeSlotInto (acc : Array ArenaSlot) (entry : ArenaSlot) : Array ArenaSlot :=
  if !acc.any (fun (o, _) => o == entry.1) then
    acc.push entry
  else
    acc.map fun (o, p) =>
      if o == entry.1 then (if p == entry.2 then (o, p) else (o, none)) else (o, p)

private def mergeSlotArrays (a b : Array ArenaSlot) : Array ArenaSlot :=
  b.foldl mergeSlotInto a

/-- Maximum static byte offset / bump / zero-fill length admitted per arena operation (`64 KiB`),
preventing both mod-`2^256` pointer wraparound and `2^64` memory-expansion OOG divergence. -/
private def maxArenaByteBound : Nat := 65536

def noteFlatStructAlloc (startBinding : String) (memberBindings : Array String) : M Unit :=
  modify fun e =>
    { e with arenaState :=
        { e.arenaState with
          flatStructAllocs := e.arenaState.flatStructAllocs.push (startBinding, memberBindings)
          flatStructMemberVars := mergeStringArrays e.arenaState.flatStructMemberVars memberBindings } }

def noteFlatStructMembers (memberBindings : Array String) : M Unit :=
  modify fun e =>
    { e with arenaState :=
        { e.arenaState with
          flatStructMemberVars := mergeStringArrays e.arenaState.flatStructMemberVars memberBindings } }

def noteScopedHighLevelMemory : M Unit :=
  modify fun e =>
    { e with arenaState := { e.arenaState with usedScopedHighLevelMemory := true } }

private def slotStrictlyContained (isolatedCaps : Array (String × Nat)) : ArenaSlot → Bool
  | (o, some off) =>
      match isolatedCaps.find? (·.1 == o) with
      | some (_, cap) => off + 32 ≤ cap
      | none => false
  | (_, none) => false

private def slotsMayOverlap (isolatedCaps : Array (String × Nat))
    (rewindPairs : Array (String × String)) : ArenaSlot → ArenaSlot → Bool
  | s1@(o1, a?), s2@(o2, b?) =>
      if rewindPairs.contains (o1, o2) || rewindPairs.contains (o2, o1) then true
      else if o1 == o2 then
        match a?, b? with
        | some a, some b => !(a + 32 ≤ b || b + 32 ≤ a)
        | _, _ => true
      else
        !(slotStrictlyContained isolatedCaps s1 && slotStrictlyContained isolatedCaps s2)

private def slotArraysMayOverlap (isolatedCaps : Array (String × Nat))
    (rewindPairs : Array (String × String)) (xs ys : Array ArenaSlot) : Bool :=
  xs.any fun x => ys.any fun y => slotsMayOverlap isolatedCaps rewindPairs x y

private def singleRhs? (allBindings : List (String × Expr)) (b : String) : Option Expr :=
  match allBindings.filterMap (fun (lhs, rhs) => if lhs == b then some rhs else none) with
  | [rhs] => some rhs
  | _ => none

private def constLitVal? (allBindings : List (String × Expr)) : Nat → Expr → Option Nat
  | 0, _ => none
  | _ + 1, .literal k => if k ≤ maxArenaByteBound then some k else none
  | fuel + 1, .localVar b =>
      match singleRhs? allBindings b with
      | some rhs => constLitVal? allBindings fuel rhs
      | none => none
  | fuel + 1, .bitAnd a (.literal m) =>
      if m == 2 ^ 256 - 1 then constLitVal? allBindings fuel a else none
  | fuel + 1, .bitAnd (.literal m) b =>
      if m == 2 ^ 256 - 1 then constLitVal? allBindings fuel b else none
  | _, _ => none

private def evalConstCapAux (constVars : Array (String × Nat)) : Nat → Expr → Option Nat
  | 0, _ => none
  | _ + 1, .literal k => if k ≤ maxArenaByteBound then some k else none
  | _ + 1, .localVar b => (constVars.find? (·.1 == b)).map Prod.snd
  | fuel + 1, .bitAnd a (.literal m) | fuel + 1, .bitAnd (.literal m) a =>
      if m == 2 ^ 256 - 1 then evalConstCapAux constVars fuel a
      else if m ≤ maxArenaByteBound then (evalConstCapAux constVars fuel a).map (· &&& m)
      else none
  | fuel + 1, .shl (.literal s) a =>
      if s ≤ 16 then
        (evalConstCapAux constVars fuel a).bind fun v =>
          let r := v * (2 ^ s)
          if r ≤ maxArenaByteBound then some r else none
      else none
  | fuel + 1, .add a b =>
      match evalConstCapAux constVars fuel a, evalConstCapAux constVars fuel b with
      | some x, some y => if x + y ≤ maxArenaByteBound then some (x + y) else none
      | _, _ => none
  | fuel + 1, .mul a b =>
      match evalConstCapAux constVars fuel a, evalConstCapAux constVars fuel b with
      | some x, some y => if x * y ≤ maxArenaByteBound then some (x * y) else none
      | _, _ => none
  | _, _ => none

private def pendingCapRhs? (fpAliases : Array String)
    (constVars pendingCapVars : Array (String × Nat)) : Expr → Option Nat
  | .localVar r => (pendingCapVars.find? (·.1 == r)).map Prod.snd
  | .add (.localVar v) off | .add off (.localVar v) =>
      if fpAliases.contains v then
        (evalConstCapAux constVars 16 off).filter fun c => 0 < c && c ≤ maxArenaByteBound
      else none
  | _ => none

private def exprIsSmallOffset (smallVars : Array String) : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .literal k => k ≤ maxArenaByteBound
  | _ + 1, .localVar b => smallVars.contains b
  | _ + 1, .bitAnd _ (.literal m) | _ + 1, .bitAnd (.literal m) _ => m ≤ maxArenaByteBound
  | fuel + 1, .shl (.literal s) inner => s ≤ 8 && exprIsSmallOffset smallVars fuel inner
  | fuel + 1, .add a b =>
      exprIsSmallOffset smallVars fuel a && exprIsSmallOffset smallVars fuel b
  | _, _ => false

private def exprMinSmallOffset (smallVars : Array String)
    (constVars : Array (String × Nat)) : Nat → Expr → Option Nat
  | 0, _ => none
  | _ + 1, .literal k => if k ≤ maxArenaByteBound then some k else none
  | _ + 1, .localVar b =>
      match constVars.find? (·.1 == b) with
      | some (_, c) => some c
      | none => if smallVars.contains b then some 0 else none
  | fuel + 1, .bitAnd a (.literal m) | fuel + 1, .bitAnd (.literal m) a =>
      if m == 2 ^ 256 - 1 then exprMinSmallOffset smallVars constVars fuel a
      else if m ≤ maxArenaByteBound then some 0
      else none
  | fuel + 1, .shl (.literal s) inner =>
      if s ≤ 8 then (exprMinSmallOffset smallVars constVars fuel inner).map (· * (2 ^ s))
      else none
  | fuel + 1, .add a b =>
      match exprMinSmallOffset smallVars constVars fuel a,
            exprMinSmallOffset smallVars constVars fuel b with
      | some ma, some mb => some (ma + mb)
      | _, _ => none
  | _, _ => none

private def exprFpBumpMin? (fpAliases smallVars : Array String)
    (constVars bumpVars : Array (String × Nat)) : Expr → Option Nat
  | .localVar r => (bumpVars.find? (·.1 == r)).map Prod.snd
  | .add (.localVar v) off | .add off (.localVar v) =>
      if fpAliases.contains v && exprIsSmallOffset smallVars 16 off then
        some ((exprMinSmallOffset smallVars constVars 16 off).getD 0)
      else none
  | .bitAnd a b =>
      let checkSide (inner m : Expr) : Option Nat :=
        match alignMaskModulus? m with
        | none => none
        | some k =>
            let innerMin? := match inner with
              | .localVar r => (bumpVars.find? (·.1 == r)).map Prod.snd
              | .add (.localVar v) off | .add off (.localVar v) =>
                  if fpAliases.contains v && exprIsSmallOffset smallVars 16 off then
                    some ((exprMinSmallOffset smallVars constVars 16 off).getD 0)
                  else none
              | _ => none
            match innerMin? with
            | some d => if d ≥ k then some (d - k) else none
            | none => none
      (checkSide a b).orElse fun _ => checkSide b a
  | _ => none

private def exprIsFpBumpRhs (fpAliases smallVars : Array String)
    (constVars bumpVars : Array (String × Nat)) (e : Expr) : Bool :=
  (exprFpBumpMin? fpAliases smallVars constVars bumpVars e).isSome

private def intersectBumpMinVars (a b : Array (String × Nat)) : Array (String × Nat) :=
  a.filterMap fun (k, va) =>
    (b.find? (·.1 == k)).map fun (_, vb) => (k, Nat.min va vb)

private structure RewindScanState where
  liveOrigins : Array String := #[]
  beforeRewind : Array String := #[]
  rewindPairs : Array (String × String) := #[]
  fpAliases : Array String := #[]
  smallVars : Array String := #[]
  bumpVars : Array (String × Nat) := #[]
  constVars : Array (String × Nat) := #[]
  pendingOrigin : Option String := none
  pendingCapVars : Array (String × Nat) := #[]
  seenOrigins : Array String := #[]
  isolatedCaps : Array (String × Nat) := #[]
  inLoop : Bool := false

private def mergeStringPairs (a b : Array (String × String)) : Array (String × String) :=
  b.foldl (fun acc p => if acc.contains p then acc else acc.push p) a

private def intersectConstVars (a b : Array (String × Nat)) : Array (String × Nat) :=
  a.filter fun kv => b.contains kv

private def mergeIsolatedCaps (preSeen yesSeen noSeen : Array String)
    (yesCaps noCaps : Array (String × Nat)) : Array (String × Nat) := Id.run do
  let mut out : Array (String × Nat) := #[]
  for (o, c) in yesCaps do
    if !noSeen.contains o || preSeen.contains o || noCaps.contains (o, c) then
      unless out.any (·.1 == o) do out := out.push (o, c)
  for (o, c) in noCaps do
    if !yesSeen.contains o || preSeen.contains o || yesCaps.contains (o, c) then
      unless out.any (·.1 == o) do out := out.push (o, c)
  return out

private def stmtListAlwaysTerminatesAux : Nat → List Stmt → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | fuel + 1, s :: rest =>
      let here := match s with
        | .return _ | .returnValues _ | .returnArray _ | .returnBytes _
        | .returnStorageWords _ | .returnCodeData _
        | .revertEmpty | .revertReturndata | .revertMemory _ _ | .revertError _ _
        | .panic _ | .panicCode _ | .stop => true
        | .require (.literal 0) _ | .requireError (.literal 0) _ _ => true
        | .ite _ yes no =>
            stmtListAlwaysTerminatesAux fuel yes && stmtListAlwaysTerminatesAux fuel no
        | .unsafeBlock _ inner => stmtListAlwaysTerminatesAux fuel inner
        | .matchAdt _ _ branches =>
            !branches.isEmpty && branches.all fun (_, _, b) => stmtListAlwaysTerminatesAux fuel b
        | _ => false
      here || stmtListAlwaysTerminatesAux fuel rest

private def scanArenaRewindsAux (epochBumpBindings : Array String) :
    Nat → RewindScanState → List Stmt → RewindScanState
  | 0, st, _ =>
      let nextBefore := mergeStringArrays st.beforeRewind st.liveOrigins
      { st with beforeRewind := nextBefore, fpAliases := #[], bumpVars := #[],
                pendingOrigin := none, pendingCapVars := #[], isolatedCaps := #[] }
  | _ + 1, st, [] => st
  | fuel + 1, st, s :: rest =>
      let st1 := match s with
        | .letVar b (.mload (.literal 64)) =>
            let pairs := st.beforeRewind.foldl
              (fun acc prev => if acc.contains (prev, b) then acc else acc.push (prev, b))
              st.rewindPairs
            let alreadySeen := st.seenOrigins.contains b
            let live := if st.liveOrigins.contains b then st.liveOrigins else st.liveOrigins.push b
            let nextSeen := if alreadySeen then st.seenOrigins else st.seenOrigins.push b
            let nextPending := if st.inLoop || alreadySeen then none else some b
            let nextCaps :=
              if st.inLoop || alreadySeen then st.isolatedCaps.filter (·.1 != b)
              else st.isolatedCaps
            { st with
              liveOrigins := live, rewindPairs := pairs,
              fpAliases := #[b], smallVars := st.smallVars.filter (· != b), bumpVars := #[],
              constVars := st.constVars.filter (·.1 != b),
              pendingOrigin := nextPending, pendingCapVars := #[],
              seenOrigins := nextSeen, isolatedCaps := nextCaps }
        | .letVar b rhs | .assignVar b rhs =>
            let isStructAlloc := match s with
              | .letVar _ _ => epochBumpBindings.contains b
              | _ => false
            let stPre :=
              if isStructAlloc then
                { st with fpAliases := #[], bumpVars := #[],
                          pendingOrigin := none, pendingCapVars := #[] }
              else st
            let isAlias := match rhs with
              | .localVar r => stPre.fpAliases.contains r
              | .bitAnd (.localVar r) (.literal m) | .bitAnd (.literal m) (.localVar r) =>
                  m == 2 ^ 256 - 1 && stPre.fpAliases.contains r
              | _ => false
            let baseFp := stPre.fpAliases.filter (· != b)
            let nextFp := if isAlias then baseFp.push b else baseFp
            let baseSmall := stPre.smallVars.filter (· != b)
            let nextSmall :=
              if exprIsSmallOffset stPre.smallVars 16 rhs then baseSmall.push b else baseSmall
            let baseBump := stPre.bumpVars.filter (·.1 != b)
            let nextBump := match exprFpBumpMin? stPre.fpAliases stPre.smallVars stPre.constVars stPre.bumpVars rhs with
              | some d => baseBump.push (b, d)
              | none => baseBump
            let baseConst := stPre.constVars.filter (·.1 != b)
            let nextConst := match evalConstCapAux stPre.constVars 16 rhs with
              | some c => baseConst.push (b, c)
              | none => baseConst
            let basePendCap := stPre.pendingCapVars.filter (·.1 != b)
            let nextPendCap :=
              if stPre.pendingOrigin.isSome then
                match pendingCapRhs? stPre.fpAliases stPre.constVars stPre.pendingCapVars rhs with
                | some c => basePendCap.push (b, c)
                | none => basePendCap
              else #[]
            { stPre with
              fpAliases := nextFp, smallVars := nextSmall, bumpVars := nextBump,
              constVars := nextConst, pendingCapVars := nextPendCap }
        | .mstore (.literal 64) val =>
            let nextCaps := match st.pendingOrigin with
              | some orig =>
                  if !st.inLoop then
                    match pendingCapRhs? st.fpAliases st.constVars st.pendingCapVars val with
                    | some c => (st.isolatedCaps.filter (·.1 != orig)).push (orig, c)
                    | none => st.isolatedCaps
                  else st.isolatedCaps
              | none => st.isolatedCaps
            if exprIsFpBumpRhs st.fpAliases st.smallVars st.constVars st.bumpVars val then
              { st with fpAliases := #[], bumpVars := #[],
                        pendingOrigin := none, pendingCapVars := #[], isolatedCaps := nextCaps }
            else
              let nextBefore := mergeStringArrays st.beforeRewind st.liveOrigins
              { st with beforeRewind := nextBefore, fpAliases := #[], bumpVars := #[],
                        pendingOrigin := none, pendingCapVars := #[], isolatedCaps := nextCaps }
        | .mstore (.literal off) _ =>
            if off < 0x60 && off + 32 > 0x40 then
              let nextBefore := mergeStringArrays st.beforeRewind st.liveOrigins
              { st with beforeRewind := nextBefore, fpAliases := #[], bumpVars := #[],
                        pendingOrigin := none, pendingCapVars := #[] }
            else
              { st with pendingOrigin := none, pendingCapVars := #[] }
        | .mstore _ _ | .calldatacopy _ _ _ | .returndataCopy _ _ _ =>
            { st with pendingOrigin := none, pendingCapVars := #[] }
        | .ite _ yes no =>
            let branchEntry := { st with pendingOrigin := none, pendingCapVars := #[] }
            let rYes := scanArenaRewindsAux epochBumpBindings fuel branchEntry yes
            let rNo := scanArenaRewindsAux epochBumpBindings fuel branchEntry no
            let yesTerm := stmtListAlwaysTerminatesAux 256 yes
            let noTerm := stmtListAlwaysTerminatesAux 256 no
            let mergedCaps := mergeIsolatedCaps st.seenOrigins rYes.seenOrigins rNo.seenOrigins
              rYes.isolatedCaps rNo.isolatedCaps
            let mergedSeen := mergeStringArrays rYes.seenOrigins rNo.seenOrigins
            let mergedPairs := mergeStringPairs rYes.rewindPairs rNo.rewindPairs
            if yesTerm && !noTerm then
              { rNo with rewindPairs := mergedPairs, seenOrigins := mergedSeen,
                         isolatedCaps := mergedCaps, pendingOrigin := none, pendingCapVars := #[] }
            else if noTerm && !yesTerm then
              { rYes with rewindPairs := mergedPairs, seenOrigins := mergedSeen,
                          isolatedCaps := mergedCaps, pendingOrigin := none, pendingCapVars := #[] }
            else
              { liveOrigins := mergeStringArrays rYes.liveOrigins rNo.liveOrigins
                beforeRewind := mergeStringArrays rYes.beforeRewind rNo.beforeRewind
                rewindPairs := mergedPairs
                fpAliases := rYes.fpAliases.filter rNo.fpAliases.contains
                smallVars := rYes.smallVars.filter rNo.smallVars.contains
                bumpVars := intersectBumpMinVars rYes.bumpVars rNo.bumpVars
                constVars := intersectConstVars rYes.constVars rNo.constVars
                pendingOrigin := none
                pendingCapVars := #[]
                seenOrigins := mergedSeen
                isolatedCaps := mergedCaps
                inLoop := st.inLoop }
        | .forEach _ _ b | .forEachSetBit _ _ b | .forEachWhile _ _ _ b =>
            let entry0 := { st with fpAliases := #[], smallVars := #[], bumpVars := #[],
                                    constVars := #[], pendingOrigin := none, pendingCapVars := #[],
                                    inLoop := true }
            let p1 := scanArenaRewindsAux epochBumpBindings fuel entry0 b
            let entry1 := { p1 with fpAliases := #[], smallVars := #[], bumpVars := #[],
                                    constVars := #[], pendingOrigin := none, pendingCapVars := #[],
                                    inLoop := true }
            let p2 := scanArenaRewindsAux epochBumpBindings fuel entry1 b
            { p2 with fpAliases := #[], smallVars := #[], bumpVars := #[], constVars := #[],
                      pendingOrigin := none, pendingCapVars := #[], inLoop := st.inLoop }
        | .unsafeBlock _ b => scanArenaRewindsAux epochBumpBindings fuel st b
        | .matchAdt _ _ branches =>
            let entry := { st with fpAliases := #[], bumpVars := #[], constVars := #[],
                                   pendingOrigin := none, pendingCapVars := #[] }
            branches.foldl (fun acc (_, _, b) =>
              let r := scanArenaRewindsAux epochBumpBindings fuel entry b
              { acc with
                liveOrigins := mergeStringArrays acc.liveOrigins r.liveOrigins
                beforeRewind := mergeStringArrays acc.beforeRewind r.beforeRewind
                rewindPairs := mergeStringPairs acc.rewindPairs r.rewindPairs
                seenOrigins := mergeStringArrays acc.seenOrigins r.seenOrigins
                isolatedCaps := mergeIsolatedCaps st.seenOrigins acc.seenOrigins r.seenOrigins
                  acc.isolatedCaps r.isolatedCaps
                fpAliases := #[], smallVars := #[], bumpVars := #[], constVars := #[],
                pendingOrigin := none, pendingCapVars := #[] }) entry
        | _ => st
      scanArenaRewindsAux epochBumpBindings fuel st1 rest

private def collectArenaStoreSitesAux : Nat → List Stmt → Array (Expr × Expr)
  | 0, _ => #[]
  | _ + 1, [] => #[]
  | fuel + 1, s :: rest =>
      let here := match s with
        | .mstore (.literal off) val => if off < 0x80 then #[] else #[(.literal off, val)]
        | .mstore addr val => #[(addr, val)]
        | .ite _ yes no =>
            collectArenaStoreSitesAux fuel yes ++ collectArenaStoreSitesAux fuel no
        | .forEach _ _ b | .forEachSetBit _ _ b | .forEachWhile _ _ _ b | .unsafeBlock _ b =>
            collectArenaStoreSitesAux fuel b
        | .matchAdt _ _ branches =>
            branches.foldl (fun acc (_, _, b) => acc ++ collectArenaStoreSitesAux fuel b) #[]
        | _ => #[]
      here ++ collectArenaStoreSitesAux fuel rest

private def exprOriginsAux (allBindings : List (String × Expr))
    (varOrigins : Array (String × Array ArenaSlot))
    (storeSites : Array (Expr × Expr))
    (isolatedCaps : Array (String × Nat))
    (rewindPairs : Array (String × String)) : Nat → Expr → Array ArenaSlot
  | 0, _ => #[]
  | _ + 1, .localVar b => (varOrigins.find? (·.1 == b)).map Prod.snd |>.getD #[]
  | fuel + 1, .add a b =>
      match constLitVal? allBindings 16 b, constLitVal? allBindings 16 a with
      | some k, _ =>
          (exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel a).map
            fun (o, off?) => (o, off?.map (· + k))
      | none, some k =>
          (exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel b).map
            fun (o, off?) => (o, off?.map (· + k))
      | none, none =>
          let oa := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel a
          let ob := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel b
          mergeSlotArrays (oa.map fun (o, _) => (o, none)) (ob.map fun (o, _) => (o, none))
  | fuel + 1, .bitAnd a b =>
      let isFullMask : Expr → Bool
        | .literal m => m == 2 ^ 256 - 1
        | .bitNot (.literal 0) => true
        | _ => false
      if isFullMask b then
        exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel a
      else if isFullMask a then
        exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel b
      else if isArenaAlignMask b then
        (exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel a).map
          fun (o, _) => (o, none)
      else if isArenaAlignMask a then
        (exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel b).map
          fun (o, _) => (o, none)
      else #[]
  | fuel + 1, .bitOr a b =>
      let oa := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel a
      let ob := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel b
      if b matches .literal 0 then oa
      else if a matches .literal 0 then ob
      else mergeSlotArrays (oa.map fun (o, _) => (o, none)) (ob.map fun (o, _) => (o, none))
  | fuel + 1, .shl (.literal k) (.shr (.literal k') inner) =>
      if k == k' && 1 ≤ k && k ≤ 5 then
        (exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel inner).map
          fun (o, _) => (o, none)
      else #[]
  | fuel + 1, .ite _ y n =>
      mergeSlotArrays
        (exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel y)
        (exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel n)
  | _ + 1, .mload (.literal _) => #[]
  | fuel + 1, .mload addr =>
      let aOrigs := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel addr
      if aOrigs.isEmpty then #[]
      else
        storeSites.foldl (fun acc (sAddr, sVal) =>
          let sOrigs := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel sAddr
          if slotArraysMayOverlap isolatedCaps rewindPairs aOrigs sOrigs then
            mergeSlotArrays acc
              (exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs fuel sVal)
          else acc) #[]
  | _, _ => #[]

private def computeArenaOrigins (allBindings : List (String × Expr))
    (storeSites : Array (Expr × Expr))
    (isolatedCaps : Array (String × Nat))
    (rewindPairs : Array (String × String)) : Array (String × Array ArenaSlot) := Id.run do
  let mut allNames : Array String := #[]
  let mut fpSeeds : Array String := #[]
  for (lhs, rhs) in allBindings do
    unless allNames.contains lhs do
      allNames := allNames.push lhs
    if rhs matches .mload (.literal 64) then
      unless fpSeeds.contains lhs do
        fpSeeds := fpSeeds.push lhs
  let mut varOrigins : Array (String × Array ArenaSlot) :=
    allNames.map fun b => (b, if fpSeeds.contains b then #[(b, some 0)] else #[])
  let maxIter := 2 * allNames.size * (fpSeeds.size + 1) + 4
  for _ in [:maxIter] do
    let prev := varOrigins
    for (lhs, rhs) in allBindings do
      unless rhs matches .mload (.literal 64) do
        let addSlots := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs 64 rhs
        if !addSlots.isEmpty then
          varOrigins := varOrigins.map fun (b, cur) =>
            if b == lhs then (b, mergeSlotArrays cur addSlots) else (b, cur)
    if varOrigins == prev then break
  return varOrigins

private def isCleanArenaCandidateExprAux (cands : Array String) : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .literal 0 => true
  | _ + 1, .localVar name => cands.contains name
  | fuel + 1, .ite _ yes no =>
      isCleanArenaCandidateExprAux cands fuel yes && isCleanArenaCandidateExprAux cands fuel no
  | fuel + 1, e => exprIsArenaPtrAux cands fuel e

private def exprMaySeedArenaAux (seeded : Array String) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, .ite _ yes no =>
      exprMaySeedArenaAux seeded fuel yes || exprMaySeedArenaAux seeded fuel no
  | fuel + 1, e => exprIsArenaPtrAux seeded fuel e

/-- Compute verified arena-pointer bindings `(arenaOrNullCands, seededArenaBindings)` via a
slot-aware two-stage fixpoint over `allBindings` and `storeSites`:
1. Greatest fixpoint `cands` of bindings whose every assignment is `.literal 0`, self-copy, an
   arena-pointer expression over `cands`, or a memory load from strictly-contained slots whose
   every potentially overlapping store writes a clean `cands` value at the exact same slot offset
   (rejecting forged scalars, unbumped/out-of-bounds/rewound overwrites, and misaligned partial
   overlaps).
2. Least fixpoint `seeded ⊆ cands` of bindings with at least one assignment seeded from
   `mload(0x40)` or from a memory slot with at least one seeded pointer store. -/
private def computeArenaBindingsFull (allBindings : List (String × Expr))
    (varOrigins : Array (String × Array ArenaSlot))
    (storeSites : Array (Expr × Expr))
    (isolatedCaps : Array (String × Nat))
    (rewindPairs : Array (String × String)) : Array String × Array String := Id.run do
  let isSelfVar (b : String) : Expr → Bool
    | .localVar r => r == b
    | _ => false
  let getOrigs (e : Expr) : Array ArenaSlot :=
    exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs 64 e
  let mut allNames : Array String := #[]
  for (lhs, _) in allBindings do
    unless allNames.contains lhs do
      allNames := allNames.push lhs
  let mut cands := allNames
  for _ in [:allNames.size + 1] do
    let before := cands.size
    cands := cands.filter fun b =>
      allBindings.all fun (lhs, rhs) =>
        if lhs != b || isSelfVar b rhs then true
        else match rhs with
          | .mload (.literal 64) => true
          | .mload addr =>
              if !exprIsArenaPtrAux cands 256 addr then false
              else
                let aOrigs := getOrigs addr
                if aOrigs.isEmpty || !aOrigs.all (slotStrictlyContained isolatedCaps) then false
                else
                  let overlapping := storeSites.filter fun (sAddr, _) =>
                    let sOrigs := getOrigs sAddr
                    sOrigs.isEmpty || slotArraysMayOverlap isolatedCaps rewindPairs aOrigs sOrigs
                  !overlapping.isEmpty &&
                    overlapping.all fun (sAddr, sVal) =>
                      let sOrigs := getOrigs sAddr
                      !sOrigs.isEmpty &&
                        sOrigs.all (slotStrictlyContained isolatedCaps) &&
                        aOrigs.all (fun aSlot =>
                          sOrigs.all fun sSlot =>
                            !slotsMayOverlap isolatedCaps rewindPairs aSlot sSlot ||
                              aSlot == sSlot) &&
                        isCleanArenaCandidateExprAux cands 256 sVal
          | _ => isCleanArenaCandidateExprAux cands 256 rhs
    if cands.size == before then break
  let mut seeded : Array String := #[]
  for _ in [:cands.size + 1] do
    let before := seeded.size
    for (lhs, rhs) in allBindings do
      if cands.contains lhs && !seeded.contains lhs then
        let ok := match rhs with
          | .mload (.literal 64) => true
          | .mload addr =>
              exprIsArenaPtrAux seeded 256 addr &&
                let aOrigs := getOrigs addr
                !aOrigs.isEmpty && aOrigs.all (slotStrictlyContained isolatedCaps) &&
                  storeSites.any fun (sAddr, sVal) =>
                    let sOrigs := getOrigs sAddr
                    sOrigs.any (fun sSlot => aOrigs.contains sSlot) &&
                      exprMaySeedArenaAux seeded 256 sVal
          | _ => exprMaySeedArenaAux seeded 256 rhs
        if ok then
          seeded := seeded.push lhs
    if seeded.size == before then break
  return (cands, seeded)

def computeArenaBindings (allBindings : List (String × Expr)) : Array String :=
  (computeArenaBindingsFull allBindings #[] #[] #[] #[]).2

/-- Bindings whose every assignment in `allBindings` is `Expr.calldatasize` (or a copy of another
such binding), seeded by `Expr.calldatasize`. -/
def computeCalldataSizeBindings (allBindings : List (String × Expr)) : Array String := Id.run do
  let isCds : Expr → Bool
    | .calldatasize => true
    | _ => false
  let mut allNames : Array String := #[]
  for (lhs, _) in allBindings do
    unless allNames.contains lhs do
      allNames := allNames.push lhs
  let mut cands := allNames
  for _ in [:allNames.size + 1] do
    let before := cands.size
    cands := cands.filter fun b =>
      allBindings.all fun (lhs, rhs) =>
        lhs != b || isCds rhs ||
          (match rhs with | .localVar other => cands.contains other | _ => false)
    if cands.size == before then break
  let mut seeded : Array String := #[]
  for _ in [:cands.size + 1] do
    let before := seeded.size
    for (lhs, rhs) in allBindings do
      let ok := isCds rhs ||
        (match rhs with | .localVar other => seeded.contains other | _ => false)
      if cands.contains lhs && !seeded.contains lhs && ok then
        seeded := seeded.push lhs
    if seeded.size == before then break
  return seeded

private def arenaOpKey : Expr → Nat × String
  | .localVar b => (0, b)
  | .literal n => (1, toString n)
  | .param p => (2, p)
  | _ => (3, "")

private abbrev ArenaBoundKey := Bool × String

private def arenaBoundKey : Expr → Option ArenaBoundKey
  | .localVar b => some (false, b)
  | .param p => some (true, p)
  | .bitAnd a (.literal m) | .bitAnd (.literal m) a =>
      if m == 2 ^ 256 - 1 then arenaBoundKey a else none
  | _ => none

private def mergeMinBounds (a b : Array (ArenaBoundKey × Nat)) : Array (ArenaBoundKey × Nat) := Id.run do
  let mut out := a
  for (k, vb) in b do
    match out.find? (·.1 == k) with
    | some (_, va) =>
        let m := Nat.min va vb
        out := out.map fun (x, v) => if x == k then (x, m) else (x, v)
    | none => out := out.push (k, vb)
  return out

private def intersectMaxBounds (a b : Array (ArenaBoundKey × Nat)) : Array (ArenaBoundKey × Nat) :=
  a.filterMap fun (k, va) =>
    (b.find? (·.1 == k)).map fun (_, vb) => (k, Nat.max va vb)

private def exprUpperBoundAux (bounds : Array (ArenaBoundKey × Nat))
    (nonZeroKeys : Array ArenaBoundKey) : Nat → Expr → Option Nat
  | 0, _ => none
  | _ + 1, .literal k => if k ≤ maxArenaByteBound then some k else none
  | _ + 1, .localVar b => (bounds.find? (·.1 == (false, b))).map Prod.snd
  | _ + 1, .param p => (bounds.find? (·.1 == (true, p))).map Prod.snd
  | fuel + 1, .bitAnd a b =>
      match exprUpperBoundAux bounds nonZeroKeys fuel a,
            exprUpperBoundAux bounds nonZeroKeys fuel b with
      | some x, some y => some (Nat.min x y)
      | some x, none => some x
      | none, some y => some y
      | none, none => none
  | _ + 1, .mod _ (.literal m) =>
      if 0 < m && m ≤ maxArenaByteBound + 1 then some (m - 1) else none
  | fuel + 1, .div a (.literal d) =>
      if d == 0 then none
      else (exprUpperBoundAux bounds nonZeroKeys fuel a).map (· / d)
  | fuel + 1, .shr (.literal k) a =>
      if k ≥ 256 then some 0
      else if k ≥ 240 then some (2 ^ (256 - k) - 1)
      else (exprUpperBoundAux bounds nonZeroKeys fuel a).map (· / (2 ^ k))
  | fuel + 1, .shl (.literal s) a =>
      if s > 16 then none
      else
        (exprUpperBoundAux bounds nonZeroKeys fuel a).bind fun ua =>
          let v := ua * (2 ^ s)
          if v ≤ maxArenaByteBound then some v else none
  | fuel + 1, .add a b | fuel + 1, .bitOr a b | fuel + 1, .bitXor a b =>
      match exprUpperBoundAux bounds nonZeroKeys fuel a,
            exprUpperBoundAux bounds nonZeroKeys fuel b with
      | some ua, some ub => if ua + ub ≤ maxArenaByteBound then some (ua + ub) else none
      | _, _ => none
  | fuel + 1, .mul a b =>
      match exprUpperBoundAux bounds nonZeroKeys fuel a,
            exprUpperBoundAux bounds nonZeroKeys fuel b with
      | some ua, some ub => if ua * ub ≤ maxArenaByteBound then some (ua * ub) else none
      | _, _ => none
  | fuel + 1, .sub a b =>
      match a, b with
      | .literal ma, .literal mb =>
          if mb ≤ ma && ma - mb ≤ maxArenaByteBound then some (ma - mb) else none
      | _, .literal 1 =>
          if (arenaBoundKey a).any nonZeroKeys.contains then
            (exprUpperBoundAux bounds nonZeroKeys fuel a).map fun ua =>
              if ua == 0 then 0 else ua - 1
          else none
      | _, _ => none
  | fuel + 1, .min a b =>
      match exprUpperBoundAux bounds nonZeroKeys fuel a,
            exprUpperBoundAux bounds nonZeroKeys fuel b with
      | some ua, some ub => some (Nat.min ua ub)
      | some ua, none => some ua
      | none, some ub => some ub
      | none, none => none
  | fuel + 1, .max a b | fuel + 1, .ite _ a b =>
      match exprUpperBoundAux bounds nonZeroKeys fuel a,
            exprUpperBoundAux bounds nonZeroKeys fuel b with
      | some ua, some ub => some (Nat.max ua ub)
      | _, _ => none
  | _ + 1, .eq _ _ | _ + 1, .lt _ _ | _ + 1, .gt _ _ | _ + 1, .le _ _ | _ + 1, .ge _ _
  | _ + 1, .slt _ _ | _ + 1, .sgt _ _ | _ + 1, .logicalNot _
  | _ + 1, .logicalAnd _ _ | _ + 1, .logicalOr _ _ => some 1
  | _, _ => none

private def condUpperBoundsAux (curBounds : Array (ArenaBoundKey × Nat))
    (nonZeroKeys : Array ArenaBoundKey)
    (boolUpper : Array (String × Array (ArenaBoundKey × Nat) × Array (ArenaBoundKey × Nat))) :
    Nat → Expr → Array (ArenaBoundKey × Nat) × Array (ArenaBoundKey × Nat)
  | 0, _ => (#[], #[])
  | _ + 1, .localVar b =>
      match boolUpper.find? fun (k, _, _) => k == b with
      | some (_, tb, fb) => (tb, fb)
      | none => (#[], #[])
  | fuel + 1, .logicalNot inner =>
      let (t, f) := condUpperBoundsAux curBounds nonZeroKeys boolUpper fuel inner
      (f, t)
  | fuel + 1, .logicalAnd a b =>
      let (ta, _) := condUpperBoundsAux curBounds nonZeroKeys boolUpper fuel a
      let (tb, _) := condUpperBoundsAux curBounds nonZeroKeys boolUpper fuel b
      (mergeMinBounds ta tb, #[])
  | fuel + 1, .logicalOr a b =>
      let (ta, fa) := condUpperBoundsAux curBounds nonZeroKeys boolUpper fuel a
      let (tb, fb) := condUpperBoundsAux curBounds nonZeroKeys boolUpper fuel b
      (intersectMaxBounds ta tb, mergeMinBounds fa fb)
  | _ + 1, .le x y | _ + 1, .ge y x =>
      let t := match arenaBoundKey x, exprUpperBoundAux curBounds nonZeroKeys 16 y with
        | some kx, some uy => #[(kx, uy)]
        | _, _ => #[]
      let f := match arenaBoundKey y, exprUpperBoundAux curBounds nonZeroKeys 16 x with
        | some ky, some ux => if 0 < ux then #[(ky, ux - 1)] else #[]
        | _, _ => #[]
      (t, f)
  | _ + 1, .lt x y | _ + 1, .gt y x =>
      let t := match arenaBoundKey x, exprUpperBoundAux curBounds nonZeroKeys 16 y with
        | some kx, some uy => if 0 < uy then #[(kx, uy - 1)] else #[]
        | _, _ => #[]
      let f := match arenaBoundKey y, exprUpperBoundAux curBounds nonZeroKeys 16 x with
        | some ky, some ux => #[(ky, ux)]
        | _, _ => #[]
      (t, f)
  | _ + 1, .eq x y =>
      let t1 := match arenaBoundKey x, exprUpperBoundAux curBounds nonZeroKeys 16 y with
        | some kx, some uy => #[(kx, uy)]
        | _, _ => #[]
      let t2 := match arenaBoundKey y, exprUpperBoundAux curBounds nonZeroKeys 16 x with
        | some ky, some ux => #[(ky, ux)]
        | _, _ => #[]
      (mergeMinBounds t1 t2, #[])
  | _, _ => (#[], #[])

private def condNonZeroKeys (e : Expr) : Array ArenaBoundKey × Array ArenaBoundKey :=
  match e with
  | .lt (.literal 0) x | .gt x (.literal 0) =>
      match arenaBoundKey x with | some kx => (#[kx], #[]) | none => (#[], #[])
  | .eq x (.literal 0) | .eq (.literal 0) x | .le x (.literal 0) | .ge (.literal 0) x =>
      match arenaBoundKey x with | some kx => (#[], #[kx]) | none => (#[], #[])
  | _ => (#[], #[])

private def stmtAssignedVarNamesAux : Nat → List Stmt → Array String
  | 0, _ => #[]
  | _ + 1, [] => #[]
  | fuel + 1, s :: rest =>
      let here := match s with
        | .letVar b _ | .assignVar b _ => #[b]
        | .internalCallAssign bs _ _ | .externalCallBind bs _ _ => bs.toArray
        | .tryExternalCallBind okB bs _ _ => bs.toArray.push okB
        | .ite _ y n => stmtAssignedVarNamesAux fuel y ++ stmtAssignedVarNamesAux fuel n
        | .forEach v _ b | .forEachSetBit v _ b | .forEachWhile v _ _ b =>
            #[v] ++ stmtAssignedVarNamesAux fuel b
        | .unsafeBlock _ b => stmtAssignedVarNamesAux fuel b
        | .matchAdt _ _ branches =>
            branches.foldl (fun acc (_, vs, b) => acc ++ vs.toArray ++ stmtAssignedVarNamesAux fuel b) #[]
        | _ => #[]
      here ++ stmtAssignedVarNamesAux fuel rest

private def stmtListGrowsArenaAux (arenaBindings : Array String) : Nat → List Stmt → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | fuel + 1, s :: rest =>
      let hasAdd : Expr → Bool := fun e => e.anyDeep fun | .add _ _ => true | _ => false
      let here := match s with
        | .mstore (.literal 64) _ => true
        | .letVar b rhs | .assignVar b rhs => arenaBindings.contains b && hasAdd rhs
        | .ite _ y n =>
            stmtListGrowsArenaAux arenaBindings fuel y || stmtListGrowsArenaAux arenaBindings fuel n
        | .forEach _ _ b | .forEachSetBit _ _ b | .forEachWhile _ _ _ b | .unsafeBlock _ b =>
            stmtListGrowsArenaAux arenaBindings fuel b
        | .matchAdt _ _ branches =>
            branches.any fun (_, _, b) => stmtListGrowsArenaAux arenaBindings fuel b
        | _ => false
      here || stmtListGrowsArenaAux arenaBindings fuel rest

private def extractGuardedArenaVar (arenaBindings : Array String) : Expr → Option String
  | .localVar v => if arenaBindings.contains v then some v else none
  | .bitAnd a b =>
      if isArenaAlignMask b then extractGuardedArenaVar arenaBindings a
      else if isArenaAlignMask a then extractGuardedArenaVar arenaBindings b
      else none
  | _ => none

/-- Forward MUST-non-null & upper-bound state tracking arena bindings, exact `(orig, byteOff)`
pointer slots, and non-negative scalar upper bounds `≤ 65536` on ALL paths reaching the current
program point. -/
private structure ArenaMustState where
  mustNonNull : Array String := #[]
  mustPtrSlots : Array (String × Nat) := #[]
  boolGuards : Array (String × Array String × Array String) := #[]
  varUpperBounds : Array (ArenaBoundKey × Nat) := #[]
  nonZeroKeys : Array ArenaBoundKey := #[]
  boolUpperBounds : Array (String × Array (ArenaBoundKey × Nat) × Array (ArenaBoundKey × Nat)) := #[]
  boolCopies : Array (String × String) := #[]
  fpAliases : Array String := #[]
  smallVars : Array String := #[]
  constVars : Array (String × Nat) := #[]
  bumpVars : Array (String × Nat) := #[]
  fpDirty : Bool := false
  unseededKeys : Array (Nat × String) := #[]
  badLenKeys : Array (Nat × String) := #[]
  exhausted : Bool := false
  deriving Inhabited

private def condNonNullGuardsAux (arenaBindings : Array String)
    (boolGuards : Array (String × Array String × Array String)) :
    Nat → Expr → Array String × Array String
  | 0, _ => (#[], #[])
  | _ + 1, .localVar b =>
      let (t0, f0) := match boolGuards.find? fun (k, _, _) => k == b with
        | some (_, tv, fv) => (tv, fv)
        | none => (#[], #[])
      let t1 := if arenaBindings.contains b then mergeStringArrays t0 #[b] else t0
      (t1, f0)
  | fuel + 1, .logicalNot inner =>
      let (t, f) := condNonNullGuardsAux arenaBindings boolGuards fuel inner
      (f, t)
  | fuel + 1, .logicalAnd a b =>
      let (ta, _) := condNonNullGuardsAux arenaBindings boolGuards fuel a
      let (tb, _) := condNonNullGuardsAux arenaBindings boolGuards fuel b
      (mergeStringArrays ta tb, #[])
  | fuel + 1, .logicalOr a b =>
      let (ta, fa) := condNonNullGuardsAux arenaBindings boolGuards fuel a
      let (tb, fb) := condNonNullGuardsAux arenaBindings boolGuards fuel b
      (ta.filter tb.contains, mergeStringArrays fa fb)
  | _ + 1, .eq a (.literal 0) | _ + 1, .eq (.literal 0) a
  | _ + 1, .le a (.literal 0) | _ + 1, .ge (.literal 0) a =>
      match extractGuardedArenaVar arenaBindings a with
      | some v => (#[], #[v])
      | none => (#[], #[])
  | _ + 1, .gt a (.literal 0) | _ + 1, .lt (.literal 0) a =>
      match extractGuardedArenaVar arenaBindings a with
      | some v => (#[v], #[])
      | none => (#[], #[])
  | _, _ => (#[], #[])

private def exprMustBeArenaPtrAux (arenaBindings : Array String)
    (allBindings : List (String × Expr))
    (varOrigins : Array (String × Array ArenaSlot))
    (storeSites : Array (Expr × Expr))
    (isolatedCaps : Array (String × Nat))
    (rewindPairs : Array (String × String))
    (st : ArenaMustState) : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .mload (.literal 64) => true
  | fuel + 1, .mload addr =>
      exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel addr &&
        let aOrigs := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs 64 addr
        !aOrigs.isEmpty && aOrigs.all fun (o, off?) =>
          slotStrictlyContained isolatedCaps (o, off?) &&
            match off? with
            | some off => st.mustPtrSlots.contains (o, off)
            | none => false
  | _ + 1, .localVar name =>
      arenaBindings.contains name && st.mustNonNull.contains name
  | fuel + 1, .add a b =>
      (exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel a &&
        (exprUpperBoundAux st.varUpperBounds st.nonZeroKeys 32 b).isSome) ||
      (exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel b &&
        (exprUpperBoundAux st.varUpperBounds st.nonZeroKeys 32 a).isSome)
  | fuel + 1, .bitAnd a b =>
      (exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel a &&
        isArenaAlignMask b) ||
      (isArenaAlignMask a &&
        exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel b)
  | fuel + 1, .bitOr a b =>
      (exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel a &&
        (exprUpperBoundAux st.varUpperBounds st.nonZeroKeys 32 b).isSome) ||
      ((exprUpperBoundAux st.varUpperBounds st.nonZeroKeys 32 a).isSome &&
        exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel b)
  | fuel + 1, .shl (.literal k) (.shr (.literal k') inner) =>
      k == k' && 1 ≤ k && k ≤ 5 &&
        exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel inner
  | fuel + 1, .ite _ yes no =>
      exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel yes &&
      exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites isolatedCaps rewindPairs st fuel no
  | _ + 1, _ => false

private def joinBoolGuards (condAliases : Array String) (condTrue condFalse : Array String)
    (yesAssigned noAssigned : Array String) (yesIsEmpty noIsEmpty : Bool)
    (preYes preNo : Array (String × Array String × Array String)) :
    Array (String × Array String × Array String) := Id.run do
  let mut keys : Array String := #[]
  for (k, _, _) in preYes do
    unless keys.contains k do keys := keys.push k
  for (k, _, _) in preNo do
    unless keys.contains k do keys := keys.push k
  for k in condAliases do
    unless keys.contains k do keys := keys.push k
  let mut out : Array (String × Array String × Array String) := #[]
  for k in keys do
    let (ty, fy) := match preYes.find? (fun (x, _, _) => x == k) with
      | some (_, t, f) => (t, f)
      | none => (#[], #[])
    let (tn, fn) := match preNo.find? (fun (x, _, _) => x == k) with
      | some (_, t, f) => (t, f)
      | none => (#[], #[])
    let tJoined :=
      if noIsEmpty && condAliases.contains k then
        mergeStringArrays (condTrue.filter (!yesAssigned.contains ·)) ty
      else
        ty.filter tn.contains
    let fJoined :=
      if yesIsEmpty && condAliases.contains k then
        mergeStringArrays (condFalse.filter (!noAssigned.contains ·)) fn
      else
        fy.filter fn.contains
    if !tJoined.isEmpty || !fJoined.isEmpty then
      out := out.push (k, tJoined, fJoined)
  return out

private def joinBoolUpperBounds (condAliases : Array String)
    (condTrueB condFalseB : Array (ArenaBoundKey × Nat))
    (yesAssigned noAssigned : Array String) (yesIsEmpty noIsEmpty : Bool)
    (preYes preNo : Array (String × Array (ArenaBoundKey × Nat) × Array (ArenaBoundKey × Nat))) :
    Array (String × Array (ArenaBoundKey × Nat) × Array (ArenaBoundKey × Nat)) := Id.run do
  let mut keys : Array String := #[]
  for (k, _, _) in preYes do
    unless keys.contains k do keys := keys.push k
  for (k, _, _) in preNo do
    unless keys.contains k do keys := keys.push k
  for k in condAliases do
    unless keys.contains k do keys := keys.push k
  let mut out : Array (String × Array (ArenaBoundKey × Nat) × Array (ArenaBoundKey × Nat)) := #[]
  for k in keys do
    let (ty, fy) := match preYes.find? (fun (x, _, _) => x == k) with
      | some (_, t, f) => (t, f)
      | none => (#[], #[])
    let (tn, fn) := match preNo.find? (fun (x, _, _) => x == k) with
      | some (_, t, f) => (t, f)
      | none => (#[], #[])
    let tJoined :=
      if noIsEmpty && condAliases.contains k then
        mergeMinBounds (condTrueB.filter fun ((isP, vn), _) => isP || !yesAssigned.contains vn) ty
      else
        intersectMaxBounds ty tn
    let fJoined :=
      if yesIsEmpty && condAliases.contains k then
        mergeMinBounds (condFalseB.filter fun ((isP, vn), _) => isP || !noAssigned.contains vn) fn
      else
        intersectMaxBounds fy fn
    if !tJoined.isEmpty || !fJoined.isEmpty then
      out := out.push (k, tJoined, fJoined)
  return out

private def collectUnseededArenaOpsAux (arenaBindings fpSaves epochBumpBindings : Array String)
    (allBindings : List (String × Expr))
    (varOrigins : Array (String × Array ArenaSlot))
    (storeSites : Array (Expr × Expr))
    (isolatedCaps : Array (String × Nat))
    (rewindPairs : Array (String × String)) :
    Nat → ArenaMustState → List Stmt → ArenaMustState
  | 0, st, _ => { st with exhausted := true }
  | _ + 1, st, [] => st
  | fuel + 1, st, s :: rest =>
      let mustPtr (cur : ArenaMustState) (e : Expr) : Bool :=
        exprMustBeArenaPtrAux arenaBindings allBindings varOrigins storeSites
          isolatedCaps rewindPairs cur 128 e
      let getOrigs (e : Expr) : Array ArenaSlot :=
        exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs 64 e
      let st1 : ArenaMustState := match s with
        | .letVar b rhs | .assignVar b rhs =>
            let badLoad := match rhs with
              | .mload (.literal 64) =>
                  if st.fpDirty then #[arenaOpKey (.literal 64)] else #[]
              | .mload (.literal off) =>
                  if off + 32 ≤ 0x80 then #[] else #[arenaOpKey (.literal off)]
              | .mload addr =>
                  if mustPtr st addr then #[] else #[arenaOpKey addr]
              | _ => #[]
            let strippedVars := st.mustNonNull.filter (· != b)
            let nextVars :=
              if arenaBindings.contains b && mustPtr st rhs then strippedVars.push b
              else strippedVars
            let nextSlotsOnAlloc :=
              if rhs matches .mload (.literal 64) then
                st.mustPtrSlots.filter fun (o2, _) => o2 != b
              else st.mustPtrSlots
            let cleanedGuards := st.boolGuards.filterMap fun (k, tv, fv) =>
              if k == b then none
              else
                let tv' := tv.filter (· != b)
                let fv' := fv.filter (· != b)
                if tv'.isEmpty && fv'.isEmpty then none else some (k, tv', fv')
            let (rhsTrue, rhsFalse) := condNonNullGuardsAux arenaBindings cleanedGuards 64 rhs
            let nextGuards :=
              if !rhsTrue.isEmpty || !rhsFalse.isEmpty then
                cleanedGuards.push (b, rhsTrue, rhsFalse)
              else cleanedGuards
            let bk : ArenaBoundKey := (false, b)
            let strippedUpper := st.varUpperBounds.filter (·.1 != bk)
            let nextUpper := match exprUpperBoundAux st.varUpperBounds st.nonZeroKeys 32 rhs with
              | some ub => strippedUpper.push (bk, ub)
              | none => strippedUpper
            let nextNz :=
              let baseNz := st.nonZeroKeys.filter (· != bk)
              match rhs with
              | .literal k => if k > 0 then baseNz.push bk else baseNz
              | _ =>
                  if (arenaBoundKey rhs).any st.nonZeroKeys.contains then baseNz.push bk
                  else baseNz
            let cleanedBoolUpper := st.boolUpperBounds.filterMap fun (k, tb, fb) =>
              if k == b then none
              else
                let tb' := tb.filter (·.1 != bk)
                let fb' := fb.filter (·.1 != bk)
                if tb'.isEmpty && fb'.isEmpty then none else some (k, tb', fb')
            let (rhsTb, rhsFb) :=
              condUpperBoundsAux st.varUpperBounds st.nonZeroKeys cleanedBoolUpper 32 rhs
            let nextBoolUpper :=
              if !rhsTb.isEmpty || !rhsFb.isEmpty then
                cleanedBoolUpper.push (b, rhsTb, rhsFb)
              else cleanedBoolUpper
            let baseCopies := st.boolCopies.filter fun (dst, src) => dst != b && src != b
            let nextCopies := match rhs with
              | .localVar r =>
                  let trans := baseCopies.filterMap fun (dst, src) =>
                    if dst == r then some (b, src) else none
                  mergeStringPairs (baseCopies.push (b, r)) trans
              | _ => baseCopies
            let isStructAlloc := match s with
              | .letVar _ _ => epochBumpBindings.contains b
              | _ => false
            let stFp :=
              if isStructAlloc then { st with fpAliases := #[], bumpVars := #[] }
              else st
            let (nextFp, nextSmall, nextConst, nextBump) :=
              if rhs matches .mload (.literal 64) then
                (#[b], stFp.smallVars.filter (· != b), stFp.constVars.filter (·.1 != b), #[])
              else
                let isAlias := match rhs with
                  | .localVar r => stFp.fpAliases.contains r
                  | .bitAnd (.localVar r) (.literal m) | .bitAnd (.literal m) (.localVar r) =>
                      m == 2 ^ 256 - 1 && stFp.fpAliases.contains r
                  | _ => false
                let bFp := stFp.fpAliases.filter (· != b)
                let bSm := stFp.smallVars.filter (· != b)
                let bCs := stFp.constVars.filter (·.1 != b)
                let nextCs := match evalConstCapAux stFp.constVars 16 rhs with
                  | some c => bCs.push (b, c)
                  | none => bCs
                let bBm := stFp.bumpVars.filter (·.1 != b)
                let nextBm := match exprFpBumpMin? stFp.fpAliases stFp.smallVars stFp.constVars stFp.bumpVars rhs with
                  | some d => bBm.push (b, d)
                  | none => bBm
                (if isAlias then bFp.push b else bFp,
                 if exprIsSmallOffset stFp.smallVars 16 rhs then bSm.push b else bSm,
                 nextCs,
                 nextBm)
            let allBad := st.unseededKeys ++ badLoad
            { st with
              mustNonNull := nextVars
              mustPtrSlots := nextSlotsOnAlloc
              boolGuards := nextGuards
              varUpperBounds := nextUpper
              nonZeroKeys := nextNz
              boolUpperBounds := nextBoolUpper
              boolCopies := nextCopies
              fpAliases := nextFp
              smallVars := nextSmall
              constVars := nextConst
              bumpVars := nextBump
              unseededKeys := allBad }
        | .mstore (.literal 64) val =>
            let isSaved := match val with | .localVar b => fpSaves.contains b | _ => false
            let bad := if isSaved || (!st.fpDirty && mustPtr st val) then #[] else #[arenaOpKey val]
            let isBump := exprIsFpBumpRhs st.fpAliases st.smallVars st.constVars st.bumpVars val
            let nextSlots := if isBump then st.mustPtrSlots else #[]
            let allBad := st.unseededKeys ++ bad
            { st with
              mustPtrSlots := nextSlots
              fpAliases := #[]
              bumpVars := #[]
              fpDirty := false
              unseededKeys := allBad }
        | .mstore (.literal off) _ =>
            let overlapsFp := off < 0x60 && off + 32 > 0x40
            let bad := if off + 32 ≤ 0x80 then #[] else #[arenaOpKey (.literal off)]
            { st with
              fpAliases := if overlapsFp then #[] else st.fpAliases
              bumpVars := if overlapsFp then #[] else st.bumpVars
              fpDirty := st.fpDirty || overlapsFp
              unseededKeys := st.unseededKeys ++ bad }
        | .mstore addr val =>
            let bad := if mustPtr st addr then #[] else #[arenaOpKey addr]
            let aOrigs := getOrigs addr
            let killOverlapping (slots : Array (String × Nat)) : Array (String × Nat) :=
              slots.filter fun (o2, off2) =>
                !aOrigs.isEmpty &&
                  !aOrigs.any fun s1 =>
                    slotsMayOverlap isolatedCaps rewindPairs s1 (o2, some off2)
            let nextSlots :=
              if mustPtr st val then
                match aOrigs.toList with
                | [(orig, some off)] =>
                    let filtered := killOverlapping st.mustPtrSlots
                    if slotStrictlyContained isolatedCaps (orig, some off) &&
                        !rewindPairs.any (fun (x, y) => x == orig || y == orig) &&
                        !filtered.contains (orig, off) then
                      filtered.push (orig, off)
                    else filtered
                | _ => killOverlapping st.mustPtrSlots
              else killOverlapping st.mustPtrSlots
            { st with mustPtrSlots := nextSlots, unseededKeys := st.unseededKeys ++ bad }
        | .calldatacopy dst _ len =>
            let bad := if mustPtr st dst then #[] else #[arenaOpKey dst]
            let badLen :=
              if (exprUpperBoundAux st.varUpperBounds st.nonZeroKeys 32 len).isSome then #[]
              else #[arenaOpKey len]
            let dOrigs := getOrigs dst
            let nextSlots := st.mustPtrSlots.filter fun (o2, off2) =>
              !dOrigs.isEmpty &&
                !dOrigs.any fun (do1, _) =>
                  slotsMayOverlap isolatedCaps rewindPairs (do1, none) (o2, some off2)
            { st with
              mustPtrSlots := nextSlots
              unseededKeys := st.unseededKeys ++ bad
              badLenKeys := st.badLenKeys ++ badLen }
        | .require cond _ | .requireError cond _ _ =>
            let mergeBk (xs ys : Array ArenaBoundKey) : Array ArenaBoundKey :=
              ys.foldl (fun acc x => if acc.contains x then acc else acc.push x) xs
            let (tVars, _) := condNonNullGuardsAux arenaBindings st.boolGuards 64 cond
            let (tUb, _) :=
              condUpperBoundsAux st.varUpperBounds st.nonZeroKeys st.boolUpperBounds 32 cond
            let (tNz, _) := condNonZeroKeys cond
            { st with
              mustNonNull := mergeStringArrays st.mustNonNull tVars
              varUpperBounds := mergeMinBounds st.varUpperBounds tUb
              nonZeroKeys := mergeBk st.nonZeroKeys tNz }
        | .ite cond yes no =>
            let mergeBk (xs ys : Array ArenaBoundKey) : Array ArenaBoundKey :=
              ys.foldl (fun acc x => if acc.contains x then acc else acc.push x) xs
            let (tVars, fVars) := condNonNullGuardsAux arenaBindings st.boolGuards 64 cond
            let (tUb, fUb) :=
              condUpperBoundsAux st.varUpperBounds st.nonZeroKeys st.boolUpperBounds 32 cond
            let (tNz, fNz) := condNonZeroKeys cond
            let yesEntry := { st with
              mustNonNull := mergeStringArrays st.mustNonNull tVars
              varUpperBounds := mergeMinBounds st.varUpperBounds tUb
              nonZeroKeys := mergeBk st.nonZeroKeys tNz
              unseededKeys := #[], badLenKeys := #[] }
            let noEntry := { st with
              mustNonNull := mergeStringArrays st.mustNonNull fVars
              varUpperBounds := mergeMinBounds st.varUpperBounds fUb
              nonZeroKeys := mergeBk st.nonZeroKeys fNz
              unseededKeys := #[], badLenKeys := #[] }
            let rYes := collectUnseededArenaOpsAux arenaBindings fpSaves epochBumpBindings allBindings
              varOrigins storeSites isolatedCaps rewindPairs fuel yesEntry yes
            let rNo := collectUnseededArenaOpsAux arenaBindings fpSaves epochBumpBindings allBindings
              varOrigins storeSites isolatedCaps rewindPairs fuel noEntry no
            let yesTerm := stmtListAlwaysTerminatesAux 256 yes
            let noTerm := stmtListAlwaysTerminatesAux 256 no
            let allBad := st.unseededKeys ++ rYes.unseededKeys ++ rNo.unseededKeys
            let allBadLen := st.badLenKeys ++ rYes.badLenKeys ++ rNo.badLenKeys
            let exh := st.exhausted || rYes.exhausted || rNo.exhausted
            if yesTerm && !noTerm then
              { rNo with unseededKeys := allBad, badLenKeys := allBadLen, exhausted := exh }
            else if noTerm && !yesTerm then
              { rYes with unseededKeys := allBad, badLenKeys := allBadLen, exhausted := exh }
            else
              let condAliases : Array String := match cond with
                | .localVar cv =>
                    #[cv] ++ st.boolCopies.filterMap fun (dst, src) =>
                      if src == cv then some dst else none
                | _ => #[]
              let yesAsgn := stmtAssignedVarNamesAux 128 yes
              let noAsgn := stmtAssignedVarNamesAux 128 no
              let joinedCopies := rYes.boolCopies.filter rNo.boolCopies.contains
              { mustNonNull := rYes.mustNonNull.filter rNo.mustNonNull.contains
                mustPtrSlots := rYes.mustPtrSlots.filter rNo.mustPtrSlots.contains
                boolGuards := joinBoolGuards condAliases tVars fVars yesAsgn noAsgn
                  yes.isEmpty no.isEmpty rYes.boolGuards rNo.boolGuards
                varUpperBounds := intersectMaxBounds rYes.varUpperBounds rNo.varUpperBounds
                nonZeroKeys := rYes.nonZeroKeys.filter rNo.nonZeroKeys.contains
                boolUpperBounds := joinBoolUpperBounds condAliases tUb fUb yesAsgn noAsgn
                  yes.isEmpty no.isEmpty rYes.boolUpperBounds rNo.boolUpperBounds
                boolCopies := joinedCopies
                fpAliases := rYes.fpAliases.filter rNo.fpAliases.contains
                smallVars := rYes.smallVars.filter rNo.smallVars.contains
                constVars := intersectConstVars rYes.constVars rNo.constVars
                bumpVars := intersectBumpMinVars rYes.bumpVars rNo.bumpVars
                fpDirty := rYes.fpDirty || rNo.fpDirty
                unseededKeys := allBad
                badLenKeys := allBadLen
                exhausted := exh }
        | .forEach loopVar cnt loopBody
        | .forEachSetBit loopVar cnt loopBody
        | .forEachWhile loopVar cnt _ loopBody =>
            let cond? : Option Expr := match s with
              | .forEachWhile _ _ c _ => some c
              | _ => none
            let isSetBit := match s with | .forEachSetBit _ _ _ => true | _ => false
            let cntUb? := exprUpperBoundAux st.varUpperBounds st.nonZeroKeys 32 cnt
            let loopGrowsBad :=
              if stmtListGrowsArenaAux arenaBindings 128 loopBody then
                match cntUb? with
                | some u => !(u ≤ 256)
                | none => true
              else false
            let bodyAsgn := stmtAssignedVarNamesAux 128 loopBody
            let invUb0 := st.varUpperBounds.filter fun ((isP, vn), _) =>
              isP || !bodyAsgn.contains vn
            let invUb :=
              if isSetBit then mergeMinBounds invUb0 #[((false, loopVar), 255)]
              else match cntUb? with
                | some u => mergeMinBounds invUb0 #[((false, loopVar), if u == 0 then 0 else u - 1)]
                | none => invUb0
            let invNz := st.nonZeroKeys.filter fun (isP, vn) =>
              isP || !bodyAsgn.contains vn
            let (invVars, invSlots, invDirty, invExh) := Id.run do
              let mut iv := st.mustNonNull
              let mut islots := st.mustPtrSlots
              let mut idirty := st.fpDirty
              let mut exh := false
              for _ in [:st.mustNonNull.size + st.mustPtrSlots.size + 3] do
                let entryV := match cond? with
                  | some c => mergeStringArrays iv (condNonNullGuardsAux arenaBindings #[] 64 c).1
                  | none => iv
                let entryUb := match cond? with
                  | some c => mergeMinBounds invUb (condUpperBoundsAux invUb invNz #[] 32 c).1
                  | none => invUb
                let r := collectUnseededArenaOpsAux arenaBindings fpSaves epochBumpBindings allBindings
                  varOrigins storeSites isolatedCaps rewindPairs fuel
                  { mustNonNull := entryV, mustPtrSlots := islots, fpDirty := idirty,
                    varUpperBounds := entryUb, nonZeroKeys := invNz } loopBody
                if r.exhausted then
                  exh := true
                  break
                let nv := iv.filter r.mustNonNull.contains
                let ns := islots.filter r.mustPtrSlots.contains
                let nd := idirty || r.fpDirty
                if nv.size == iv.size && ns.size == islots.size && nd == idirty then
                  break
                iv := nv
                islots := ns
                idirty := nd
              return (iv, islots, idirty, exh)
            let entryV := match cond? with
              | some c => mergeStringArrays invVars (condNonNullGuardsAux arenaBindings #[] 64 c).1
              | none => invVars
            let entryUb := match cond? with
              | some c => mergeMinBounds invUb (condUpperBoundsAux invUb invNz #[] 32 c).1
              | none => invUb
            let rCheck := collectUnseededArenaOpsAux arenaBindings fpSaves epochBumpBindings allBindings
              varOrigins storeSites isolatedCaps rewindPairs fuel
              { mustNonNull := entryV, mustPtrSlots := invSlots, fpDirty := invDirty,
                varUpperBounds := entryUb, nonZeroKeys := invNz } loopBody
            let afterUb := invUb0
            { mustNonNull := invVars
              mustPtrSlots := invSlots
              boolGuards := #[]
              varUpperBounds := afterUb
              nonZeroKeys := invNz
              boolUpperBounds := #[]
              fpDirty := invDirty
              unseededKeys := st.unseededKeys ++ rCheck.unseededKeys ++
                (if loopGrowsBad then #[arenaOpKey cnt] else #[])
              badLenKeys := st.badLenKeys ++ rCheck.badLenKeys
              exhausted := st.exhausted || invExh || rCheck.exhausted }
        | .unsafeBlock _ inner =>
            collectUnseededArenaOpsAux arenaBindings fpSaves epochBumpBindings allBindings
              varOrigins storeSites isolatedCaps rewindPairs fuel st inner
        | .matchAdt _ _ branches =>
            if branches.isEmpty then st
            else
              let rs := branches.map fun (_, _, b) =>
                collectUnseededArenaOpsAux arenaBindings fpSaves epochBumpBindings allBindings
                  varOrigins storeSites isolatedCaps rewindPairs fuel
                  { st with unseededKeys := #[], badLenKeys := #[] } b
              let r0 := rs[0]!
              let joinedVars := rs.foldl (fun acc r => acc.filter r.mustNonNull.contains) r0.mustNonNull
              let joinedSlots := rs.foldl (fun acc r => acc.filter r.mustPtrSlots.contains) r0.mustPtrSlots
              let joinedUb := rs.foldl (fun acc r => intersectMaxBounds acc r.varUpperBounds) r0.varUpperBounds
              let joinedNz := rs.foldl (fun acc r => acc.filter r.nonZeroKeys.contains) r0.nonZeroKeys
              let joinedDirty := rs.foldl (fun acc r => acc || r.fpDirty) false
              let allBad := rs.foldl (fun acc r => acc ++ r.unseededKeys) st.unseededKeys
              let allBadLen := rs.foldl (fun acc r => acc ++ r.badLenKeys) st.badLenKeys
              let exh := rs.foldl (fun acc r => acc || r.exhausted) st.exhausted
              { mustNonNull := joinedVars, mustPtrSlots := joinedSlots, boolGuards := #[],
                varUpperBounds := joinedUb, nonZeroKeys := joinedNz, boolUpperBounds := #[],
                fpDirty := joinedDirty,
                unseededKeys := allBad, badLenKeys := allBadLen, exhausted := exh }
        | _ => st
      collectUnseededArenaOpsAux arenaBindings fpSaves epochBumpBindings allBindings
        varOrigins storeSites isolatedCaps rewindPairs fuel st1 rest

/-- Check whether `e` contains any `Expr.mload (.literal 64)`. -/
private def exprContainsFreePointerLoad (e : Expr) : Bool :=
  e.anyDeep fun
    | .mload (.literal 64) => true
    | _ => false

/-- Check whether `stmts` reads `mload(0x40)` outside an admitted arena/save `letVar` binding
or executes `Stmt.emit` (which writes event signature/unindexed words directly at `mload(64)`
without advancing `0x40` in compiled Yul). -/
private def stmtListHasNonArenaFreePointerLoadAux (allowed : Array String) : Nat → List Stmt → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | fuel + 1, s :: rest =>
      let here := match s with
        | .emit _ _ | .rawLog _ _ _ => true
        | .letVar b (.mload (.literal 64)) => !allowed.contains b
        | .letVar _ e | .assignVar _ e | .return e | .returnCodeData e
        | .require e _ | .panicCode e | .setStorage _ e | .setStorageAddr _ e
        | .setImmutable _ e | .setStorageWord _ _ e | .storageArrayPush _ e =>
            exprContainsFreePointerLoad e
        | .requireError cond _ args =>
            exprContainsFreePointerLoad cond || args.any exprContainsFreePointerLoad
        | .revertError _ args | .internalCall _ args | .internalCallAssign _ _ args
        | .externalCallBind _ _ args | .tryExternalCallBind _ _ _ args =>
            args.any exprContainsFreePointerLoad
        | .mstore a b | .tstore a b | .revertMemory a b =>
            exprContainsFreePointerLoad a || exprContainsFreePointerLoad b
        | .calldatacopy a b c | .returndataCopy a b c =>
            exprContainsFreePointerLoad a || exprContainsFreePointerLoad b ||
              exprContainsFreePointerLoad c
        | .setMapping _ k v | .setMappingUint _ k v | .setStorageArrayElement _ k v =>
            exprContainsFreePointerLoad k || exprContainsFreePointerLoad v
        | .setMappingWord _ k _ v | .setMappingPackedWord _ k _ _ v | .setStructMember _ k _ v =>
            exprContainsFreePointerLoad k || exprContainsFreePointerLoad v
        | .setMappingChain _ ks v =>
            ks.any exprContainsFreePointerLoad || exprContainsFreePointerLoad v
        | .setMapping2 _ k1 k2 v =>
            exprContainsFreePointerLoad k1 || exprContainsFreePointerLoad k2 ||
              exprContainsFreePointerLoad v
        | .setMapping2Word _ k1 k2 _ v | .setStructMember2 _ k1 k2 _ v =>
            exprContainsFreePointerLoad k1 || exprContainsFreePointerLoad k2 ||
              exprContainsFreePointerLoad v
        | .returnValues es | .ecm _ es => es.any exprContainsFreePointerLoad
        | .ite cond yes no =>
            exprContainsFreePointerLoad cond ||
              stmtListHasNonArenaFreePointerLoadAux allowed fuel yes ||
              stmtListHasNonArenaFreePointerLoadAux allowed fuel no
        | .forEach _ cnt body | .forEachSetBit _ cnt body =>
            exprContainsFreePointerLoad cnt ||
              stmtListHasNonArenaFreePointerLoadAux allowed fuel body
        | .forEachWhile _ cnt cond body =>
            exprContainsFreePointerLoad cnt || exprContainsFreePointerLoad cond ||
              stmtListHasNonArenaFreePointerLoadAux allowed fuel body
        | .unsafeBlock _ body => stmtListHasNonArenaFreePointerLoadAux allowed fuel body
        | .matchAdt _ _ branches =>
            branches.any fun (_, _, b) => stmtListHasNonArenaFreePointerLoadAux allowed fuel b
        | _ => false
      here || stmtListHasNonArenaFreePointerLoadAux allowed fuel rest

private structure StructArenaHazardState where
  seenArenaOp : Bool := false
  liveOrigins : Array String := #[]
  rewoundOrigins : Array String := #[]
  originsBeforeStruct : Array String := #[]
  rewoundBeforeStruct : Array String := #[]
  postArenaStructVars : Array String := #[]
  deadStructVars : Array String := #[]
  fpAliases : Array String := #[]
  smallVars : Array String := #[]
  constVars : Array (String × Nat) := #[]
  bumpVars : Array (String × Nat) := #[]
  violatedDeadStruct : Bool := false

private def stmtMentionsDeadStructVars (dead : Array String) (s : Stmt) : Bool :=
  if dead.isEmpty then false
  else
    let m (e : Expr) : Bool := e.anyDeep fun
      | .localVar name => dead.contains name
      | _ => false
    let boundHit := match s with
      | .letVar b _ | .assignVar b _ | .returnBytes b | .returnArray b
      | .returnStorageWords b => dead.contains b
      | .internalCallAssign bs _ _ | .externalCallBind bs _ _ => bs.any dead.contains
      | .tryExternalCallBind okB bs _ _ => dead.contains okB || bs.any dead.contains
      | .forEach v _ _ | .forEachSetBit v _ _ | .forEachWhile v _ _ _ => dead.contains v
      | .matchAdt scr _ _ => dead.contains scr
      | _ => false
    boundHit || s.directMetadata.subexpressions.any m

private def scanStructArenaHazardsAux (flatStructAllocs : Array (String × Array String))
    (allStructMemberVars : Array String) :
    Nat → StructArenaHazardState → List Stmt → StructArenaHazardState
  | 0, st, _ => { st with violatedDeadStruct := true }
  | _ + 1, st, [] => st
  | fuel + 1, st, s :: rest =>
      let deadHit := stmtMentionsDeadStructVars st.deadStructVars s
      let st0 := { st with violatedDeadStruct := st.violatedDeadStruct || deadHit }
      let st1 : StructArenaHazardState := match s with
        | .letVar b rhs =>
            let matched := flatStructAllocs.filter fun (startB, ms) => startB == b || ms.back? == some b
            let stAfterStruct :=
              if matched.isEmpty then st0
              else
                let nextPost :=
                  if st0.seenArenaOp then
                    matched.foldl (fun acc (_, ms) => mergeStringArrays acc ms) st0.postArenaStructVars
                  else st0.postArenaStructVars
                { st0 with
                  originsBeforeStruct := mergeStringArrays st0.originsBeforeStruct st0.liveOrigins
                  rewoundBeforeStruct := mergeStringArrays st0.rewoundBeforeStruct st0.rewoundOrigins
                  postArenaStructVars := nextPost
                  fpAliases := #[]
                  bumpVars := #[] }
            let taintsPost := allStructMemberVars.contains b && rhs.anyDeep fun
              | .localVar v => stAfterStruct.postArenaStructVars.contains v
              | _ => false
            let propPost :=
              if taintsPost then mergeStringArrays stAfterStruct.postArenaStructVars #[b]
              else stAfterStruct.postArenaStructVars
            if rhs matches .mload (.literal 64) then
              { stAfterStruct with
                seenArenaOp := true
                liveOrigins := mergeStringArrays stAfterStruct.liveOrigins #[b]
                postArenaStructVars := propPost
                fpAliases := #[b]
                smallVars := stAfterStruct.smallVars.filter (· != b)
                constVars := stAfterStruct.constVars.filter (·.1 != b)
                bumpVars := #[] }
            else
              let isAlias := match rhs with
                | .localVar r => stAfterStruct.fpAliases.contains r
                | .bitAnd (.localVar r) (.literal m) | .bitAnd (.literal m) (.localVar r) =>
                    m == 2 ^ 256 - 1 && stAfterStruct.fpAliases.contains r
                | _ => false
              let bFp := stAfterStruct.fpAliases.filter (· != b)
              let bSm := stAfterStruct.smallVars.filter (· != b)
              let bCs := stAfterStruct.constVars.filter (·.1 != b)
              let nextCs := match evalConstCapAux stAfterStruct.constVars 16 rhs with
                | some c => bCs.push (b, c)
                | none => bCs
              let bBm := stAfterStruct.bumpVars.filter (·.1 != b)
              let nextBm := match exprFpBumpMin? stAfterStruct.fpAliases stAfterStruct.smallVars
                  stAfterStruct.constVars stAfterStruct.bumpVars rhs with
                | some d => bBm.push (b, d)
                | none => bBm
              { stAfterStruct with
                postArenaStructVars := propPost
                fpAliases := if isAlias then bFp.push b else bFp
                smallVars := if exprIsSmallOffset stAfterStruct.smallVars 16 rhs then bSm.push b else bSm
                constVars := nextCs
                bumpVars := nextBm }
        | .assignVar b rhs =>
            let taintsPost := allStructMemberVars.contains b && rhs.anyDeep fun
              | .localVar v => st0.postArenaStructVars.contains v
              | _ => false
            let propPost :=
              if taintsPost then mergeStringArrays st0.postArenaStructVars #[b]
              else st0.postArenaStructVars
            let isAlias := match rhs with
              | .localVar r => st0.fpAliases.contains r
              | .bitAnd (.localVar r) (.literal m) | .bitAnd (.literal m) (.localVar r) =>
                  m == 2 ^ 256 - 1 && st0.fpAliases.contains r
              | _ => false
            let bFp := st0.fpAliases.filter (· != b)
            let bSm := st0.smallVars.filter (· != b)
            let bCs := st0.constVars.filter (·.1 != b)
            let nextCs := match evalConstCapAux st0.constVars 16 rhs with
              | some c => bCs.push (b, c)
              | none => bCs
            let bBm := st0.bumpVars.filter (·.1 != b)
            let nextBm := match exprFpBumpMin? st0.fpAliases st0.smallVars st0.constVars st0.bumpVars rhs with
              | some d => bBm.push (b, d)
              | none => bBm
            { st0 with
              postArenaStructVars := propPost
              fpAliases := if isAlias then bFp.push b else bFp
              smallVars := if exprIsSmallOffset st0.smallVars 16 rhs then bSm.push b else bSm
              constVars := nextCs
              bumpVars := nextBm }
        | .mstore (.literal 64) val =>
            if exprIsFpBumpRhs st0.fpAliases st0.smallVars st0.constVars st0.bumpVars val then
              { st0 with seenArenaOp := true, fpAliases := #[], bumpVars := #[] }
            else
              { st0 with
                seenArenaOp := true
                rewoundOrigins := mergeStringArrays st0.rewoundOrigins st0.liveOrigins
                deadStructVars := mergeStringArrays st0.deadStructVars st0.postArenaStructVars
                fpAliases := #[]
                bumpVars := #[] }
        | .mstore (.literal off) _ =>
            if off < 0x60 && off + 32 > 0x40 then
              { st0 with
                seenArenaOp := true
                rewoundOrigins := mergeStringArrays st0.rewoundOrigins st0.liveOrigins
                deadStructVars := mergeStringArrays st0.deadStructVars st0.postArenaStructVars
                fpAliases := #[]
                bumpVars := #[] }
            else if off < 0x80 then st0
            else { st0 with seenArenaOp := true }
        | .mstore _ _ | .calldatacopy _ _ _ =>
            { st0 with seenArenaOp := true }
        | .ite _ yes no =>
            let rYes := scanStructArenaHazardsAux flatStructAllocs allStructMemberVars fuel st0 yes
            let rNo := scanStructArenaHazardsAux flatStructAllocs allStructMemberVars fuel st0 no
            let yesTerm := stmtListAlwaysTerminatesAux 256 yes
            let noTerm := stmtListAlwaysTerminatesAux 256 no
            let viol := st0.violatedDeadStruct || rYes.violatedDeadStruct || rNo.violatedDeadStruct
            let obs := mergeStringArrays rYes.originsBeforeStruct rNo.originsBeforeStruct
            let rbs := mergeStringArrays rYes.rewoundBeforeStruct rNo.rewoundBeforeStruct
            if yesTerm && !noTerm then
              { rNo with originsBeforeStruct := obs, rewoundBeforeStruct := rbs,
                         violatedDeadStruct := viol }
            else if noTerm && !yesTerm then
              { rYes with originsBeforeStruct := obs, rewoundBeforeStruct := rbs,
                          violatedDeadStruct := viol }
            else
              { seenArenaOp := rYes.seenArenaOp || rNo.seenArenaOp
                liveOrigins := mergeStringArrays rYes.liveOrigins rNo.liveOrigins
                rewoundOrigins := mergeStringArrays rYes.rewoundOrigins rNo.rewoundOrigins
                originsBeforeStruct := obs
                rewoundBeforeStruct := rbs
                postArenaStructVars := mergeStringArrays rYes.postArenaStructVars rNo.postArenaStructVars
                deadStructVars := mergeStringArrays rYes.deadStructVars rNo.deadStructVars
                fpAliases := rYes.fpAliases.filter rNo.fpAliases.contains
                smallVars := rYes.smallVars.filter rNo.smallVars.contains
                constVars := intersectConstVars rYes.constVars rNo.constVars
                bumpVars := intersectBumpMinVars rYes.bumpVars rNo.bumpVars
                violatedDeadStruct := viol }
        | .forEach _ _ b | .forEachSetBit _ _ b | .forEachWhile _ _ _ b =>
            let e0 := { st0 with fpAliases := #[], smallVars := #[], constVars := #[], bumpVars := #[] }
            let p1 := scanStructArenaHazardsAux flatStructAllocs allStructMemberVars fuel e0 b
            let e1 := { p1 with fpAliases := #[], smallVars := #[], constVars := #[], bumpVars := #[] }
            scanStructArenaHazardsAux flatStructAllocs allStructMemberVars fuel e1 b
        | .unsafeBlock _ b => scanStructArenaHazardsAux flatStructAllocs allStructMemberVars fuel st0 b
        | .matchAdt _ _ branches =>
            let entry := { st0 with fpAliases := #[], constVars := #[], bumpVars := #[] }
            branches.foldl (fun acc (_, _, b) =>
              let r := scanStructArenaHazardsAux flatStructAllocs allStructMemberVars fuel entry b
              { seenArenaOp := acc.seenArenaOp || r.seenArenaOp
                liveOrigins := mergeStringArrays acc.liveOrigins r.liveOrigins
                rewoundOrigins := mergeStringArrays acc.rewoundOrigins r.rewoundOrigins
                originsBeforeStruct := mergeStringArrays acc.originsBeforeStruct r.originsBeforeStruct
                rewoundBeforeStruct := mergeStringArrays acc.rewoundBeforeStruct r.rewoundBeforeStruct
                postArenaStructVars := mergeStringArrays acc.postArenaStructVars r.postArenaStructVars
                deadStructVars := mergeStringArrays acc.deadStructVars r.deadStructVars
                fpAliases := #[], smallVars := #[], constVars := #[], bumpVars := #[]
                violatedDeadStruct := acc.violatedDeadStruct || r.violatedDeadStruct }) entry
        | _ => st0
      scanStructArenaHazardsAux flatStructAllocs allStructMemberVars fuel st1 rest

private def exprBelow32Aux (below32Vars : Array String) (boolParams : Array String) :
    Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .literal k => k < 32
  | _ + 1, .localVar b => below32Vars.contains b
  | _ + 1, .param p => boolParams.contains p
  | fuel + 1, .bitAnd a b =>
      let litLt32 : Expr → Bool
        | .literal m => m < 32
        | _ => false
      litLt32 a || litLt32 b ||
        exprBelow32Aux below32Vars boolParams fuel a ||
        exprBelow32Aux below32Vars boolParams fuel b
  | _ + 1, .mod _ (.literal m) => 0 < m && m ≤ 32
  | _ + 1, .shr (.literal k) _ => k ≥ 251 && k ≤ 256
  | _ + 1, .eq _ _ | _ + 1, .lt _ _ | _ + 1, .gt _ _ | _ + 1, .le _ _ | _ + 1, .ge _ _
  | _ + 1, .slt _ _ | _ + 1, .sgt _ _ | _ + 1, .logicalNot _
  | _ + 1, .logicalAnd _ _ | _ + 1, .logicalOr _ _ => true
  | fuel + 1, .ite _ y n =>
      exprBelow32Aux below32Vars boolParams fuel y &&
      exprBelow32Aux below32Vars boolParams fuel n
  | _, _ => false

private def computeBelow32Vars (allBindings : List (String × Expr))
    (boolParams : Array String) : Array String := Id.run do
  let isSelf (b : String) : Expr → Bool
    | .localVar r => r == b
    | _ => false
  let mut allNames : Array String := #[]
  for (lhs, _) in allBindings do
    unless allNames.contains lhs do allNames := allNames.push lhs
  let mut cands := allNames
  for _ in [:allNames.size + 1] do
    let before := cands.size
    cands := cands.filter fun b =>
      allBindings.all fun (lhs, rhs) =>
        lhs != b || isSelf b rhs || exprBelow32Aux cands boolParams 128 rhs
    if cands.size == before then break
  let mut seeded : Array String := #[]
  for _ in [:cands.size + 1] do
    let before := seeded.size
    for (lhs, rhs) in allBindings do
      if cands.contains lhs && !seeded.contains lhs && !isSelf lhs rhs &&
          exprBelow32Aux seeded boolParams 128 rhs then
        seeded := seeded.push lhs
    if seeded.size == before then break
  return seeded

/-- Monotone summary tracking dependence on the transaction's `0x40` base pointer and intermediate
scalarized `Struct memory` epochs `(0x80 + 32 * k_epoch)`:
* `mayZero`: may evaluate to the null sentinel `.literal 0`
* `mayScalar`: may evaluate to a shift-independent scalar (`k`-invariant)
* `mayPtr`: may evaluate to a unit-slope affine arena pointer `(0x80 + 32 * k_ep) + δ`
* `ptrEpoch`: `some ep` when every reaching arena pointer comes from the same struct-allocation
  epoch `ep`; `none` when `mayPtr == false` or when pointers from distinct epochs have been joined
  (forbidding cross-epoch `p2 - p1` and `p1 ==/<=/</>=/> p2`)
* `invalid`: non-affine pointer op (`p + p`, `0 - p`, `p - 0x80`, `~p`, `p ^ q`, `p & 0x80`,
  `p == 0x80`, cross-epoch `p2 - p1`, misaligned pointer-slot overlap, etc.) -/
private structure ArenaValSummary where
  mayZero : Bool := false
  mayScalar : Bool := false
  mayPtr : Bool := false
  ptrEpoch : Option Nat := none
  invalid : Bool := false
  deriving BEq

private def joinArenaSummary (a b : ArenaValSummary) : ArenaValSummary :=
  let mz := a.mayZero || b.mayZero
  let ms := a.mayScalar || b.mayScalar
  let mp := a.mayPtr || b.mayPtr
  let ep := match a.mayPtr, b.mayPtr with
    | true, true => if a.ptrEpoch == b.ptrEpoch then a.ptrEpoch else none
    | true, false => a.ptrEpoch
    | false, true => b.ptrEpoch
    | false, false => none
  { mayZero := mz, mayScalar := ms, mayPtr := mp, ptrEpoch := ep,
    invalid := a.invalid || b.invalid || (ms && mp) }

private def evalArenaSummaryAux (allBindings : List (String × Expr))
    (varOrigins : Array (String × Array ArenaSlot))
    (storeSites : Array (Expr × Expr))
    (isolatedCaps : Array (String × Nat))
    (rewindPairs : Array (String × String))
    (below32Vars boolParams : Array String)
    (varSummaries : Array (String × ArenaValSummary))
    (slotSummaries : Array (ArenaSlot × ArenaValSummary))
    (varUpperBounds : Array (ArenaBoundKey × Nat))
    (nonZeroKeys : Array ArenaBoundKey)
    (hasUnknownRawStore : Bool)
    (currentEpoch : Option Nat) : Nat → Expr → ArenaValSummary
  | 0, _ => { invalid := true }
  | _ + 1, .literal 0 => { mayZero := true }
  | _ + 1, .literal _ => { mayScalar := true }
  | _ + 1, .localVar b =>
      (varSummaries.find? (·.1 == b)).map Prod.snd |>.getD { mayScalar := true }
  | _ + 1, .mload (.literal 64) => { mayPtr := true, ptrEpoch := currentEpoch }
  | _ + 1, .mload (.literal _) => { mayScalar := true }
  | fuel + 1, .mload addr =>
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel addr
      if wa.invalid || (wa.mayPtr && wa.mayScalar) then { invalid := true }
      else if hasUnknownRawStore then { invalid := true }
      else
        let aOrigs := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs 64 addr
        if aOrigs.isEmpty then
          if slotSummaries.any (fun (_, sw) => sw.mayPtr || sw.invalid) then { invalid := true }
          else { mayScalar := true }
        else
          let misalignedPtrOverlap := slotSummaries.any fun (sSlot, sSum) =>
            (sSum.mayPtr || sSum.invalid) &&
              aOrigs.any fun aSlot =>
                slotsMayOverlap isolatedCaps rewindPairs aSlot sSlot &&
                  !(slotStrictlyContained isolatedCaps aSlot &&
                    slotStrictlyContained isolatedCaps sSlot &&
                    aSlot == sSlot)
          if misalignedPtrOverlap then { invalid := true }
          else
            let acc := slotSummaries.foldl (fun acc (sSlot, sSum) =>
              if aOrigs.any (fun aSlot => slotsMayOverlap isolatedCaps rewindPairs aSlot sSlot) then
                joinArenaSummary acc sSum
              else acc) {}
            if acc.invalid then { invalid := true }
            else if acc.mayPtr then { acc with mayZero := true }
            else { mayScalar := true }
  | fuel + 1, .add a b =>
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel a
      let wb := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel b
      if wa.invalid || wb.invalid then { invalid := true }
      else if !wa.mayPtr && !wb.mayPtr then { mayScalar := true }
      else if wa.mayPtr && !wa.mayScalar && !wb.mayPtr then
        if (exprUpperBoundAux varUpperBounds nonZeroKeys 32 b).isSome then wa
        else { invalid := true }
      else if !wa.mayPtr && wb.mayPtr && !wb.mayScalar then
        if (exprUpperBoundAux varUpperBounds nonZeroKeys 32 a).isSome then wb
        else { invalid := true }
      else { invalid := true }
  | fuel + 1, .sub a b =>
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel a
      let wb := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel b
      let isStrict (w : ArenaValSummary) := !w.invalid && w.mayPtr && !w.mayZero && !w.mayScalar
      if wa.invalid || wb.invalid then { invalid := true }
      else if !wa.mayPtr && !wb.mayPtr then { mayScalar := true }
      else if isStrict wa && isStrict wb && wa.ptrEpoch.isSome && wa.ptrEpoch == wb.ptrEpoch then
        { mayScalar := true }
      else { invalid := true }
  | fuel + 1, .bitAnd a b =>
      let isLowMask : Expr → Bool
        | .literal m => m < 32
        | _ => false
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel a
      let wb := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel b
      if wa.invalid || wb.invalid then { invalid := true }
      else if !wa.mayPtr && !wb.mayPtr then { mayScalar := true }
      else if wa.mayPtr && !wa.mayScalar && !wb.mayPtr then
        if isLowMask b then { mayScalar := true }
        else if isArenaAlignMask b then wa
        else { invalid := true }
      else if !wa.mayPtr && wb.mayPtr && !wb.mayScalar then
        if isLowMask a then { mayScalar := true }
        else if isArenaAlignMask a then wb
        else { invalid := true }
      else { invalid := true }
  | fuel + 1, .bitOr a b =>
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel a
      let wb := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel b
      if wa.invalid || wb.invalid then { invalid := true }
      else if !wa.mayPtr && !wb.mayPtr then { mayScalar := true }
      else if wa.mayPtr && !wa.mayScalar && !wb.mayPtr then
        if exprBelow32Aux below32Vars boolParams 128 b then wa else { invalid := true }
      else if !wa.mayPtr && wb.mayPtr && !wb.mayScalar then
        if exprBelow32Aux below32Vars boolParams 128 a then wb else { invalid := true }
      else { invalid := true }
  | fuel + 1, .shl (.literal k) (.shr (.literal k') inner) =>
      let wi := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel inner
      if wi.invalid then { invalid := true }
      else if k == k' && 1 ≤ k && k ≤ 5 then wi
      else if !wi.mayPtr then { mayScalar := true }
      else { invalid := true }
  | fuel + 1, .eq a b | fuel + 1, .lt a b | fuel + 1, .gt a b
  | fuel + 1, .le a b | fuel + 1, .ge a b =>
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel a
      let wb := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel b
      let isStrict (w : ArenaValSummary) := !w.invalid && w.mayPtr && !w.mayZero && !w.mayScalar
      let isClean (w : ArenaValSummary) := !w.invalid && w.mayPtr && !w.mayScalar
      if wa.invalid || wb.invalid then { invalid := true }
      else if !wa.mayPtr && !wb.mayPtr then { mayScalar := true }
      else if isStrict wa && isStrict wb && wa.ptrEpoch.isSome && wa.ptrEpoch == wb.ptrEpoch then
        { mayScalar := true }
      else if isClean wa && (b matches .literal 0) then { mayScalar := true }
      else if (a matches .literal 0) && isClean wb then { mayScalar := true }
      else { invalid := true }
  | fuel + 1, .logicalNot a =>
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel a
      if wa.invalid || (wa.mayPtr && wa.mayScalar) then { invalid := true }
      else { mayScalar := true }
  | fuel + 1, .ite c y n =>
      let wc := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel c
      let wy := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel y
      let wn := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel n
      if wc.invalid || wc.mayPtr then { invalid := true }
      else joinArenaSummary wy wn
  | fuel + 1, .bitNot a =>
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel a
      if wa.invalid || wa.mayPtr then { invalid := true } else { mayScalar := true }
  | fuel + 1, .bitXor a b | fuel + 1, .slt a b | fuel + 1, .sgt a b
  | fuel + 1, .logicalAnd a b | fuel + 1, .logicalOr a b
  | fuel + 1, .mul a b | fuel + 1, .div a b | fuel + 1, .sdiv a b
  | fuel + 1, .mod a b | fuel + 1, .smod a b | fuel + 1, .shl a b | fuel + 1, .shr a b
  | fuel + 1, .sar a b | fuel + 1, .byte a b | fuel + 1, .signextend a b
  | fuel + 1, .keccak256 a b | fuel + 1, .min a b | fuel + 1, .max a b
  | fuel + 1, .wMulDown a b | fuel + 1, .wDivUp a b =>
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel a
      let wb := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel b
      if wa.invalid || wb.invalid || wa.mayPtr || wb.mayPtr then { invalid := true }
      else { mayScalar := true }
  | fuel + 1, .mulDivDown a b c | fuel + 1, .mulDivUp a b c =>
      let wa := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel a
      let wb := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel b
      let wc := evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams varSummaries slotSummaries varUpperBounds nonZeroKeys
        hasUnknownRawStore currentEpoch fuel c
      if wa.invalid || wb.invalid || wc.invalid || wa.mayPtr || wb.mayPtr || wc.mayPtr then
        { invalid := true }
      else { mayScalar := true }
  | _ + 1, e =>
      let anyRawSlot := hasUnknownRawStore ||
        slotSummaries.any fun (_, sw) => sw.mayPtr || sw.invalid
      let tainted := e.anyDeep fun
        | .mload (.literal 64) => true
        | .mload (.literal _) => false
        | .mload _ => anyRawSlot
        | .localVar b =>
            match varSummaries.find? (·.1 == b) with
            | some (_, w) => w.invalid || w.mayPtr
            | none => false
        | _ => false
      if tainted then { invalid := true } else { mayScalar := true }

private structure ArenaSummaryState where
  varSummaries : Array (String × ArenaValSummary) := #[]
  slotSummaries : Array (ArenaSlot × ArenaValSummary) := #[]
  varUpperBounds : Array (ArenaBoundKey × Nat) := #[]
  nonZeroKeys : Array ArenaBoundKey := #[]
  boolUpperBounds : Array (String × Array (ArenaBoundKey × Nat) × Array (ArenaBoundKey × Nat)) := #[]
  boolCopies : Array (String × String) := #[]
  hasUnknownRawStore : Bool := false
  currentEpoch : Option Nat := some 0
  nextEpochId : Nat := 1
  escaped : Bool := false
  deriving BEq, Inhabited

private def joinVarSummaries (a b : Array (String × ArenaValSummary)) :
    Array (String × ArenaValSummary) := Id.run do
  let mut keys : Array String := #[]
  for (k, _) in a do
    unless keys.contains k do keys := keys.push k
  for (k, _) in b do
    unless keys.contains k do keys := keys.push k
  let mut out : Array (String × ArenaValSummary) := #[]
  for k in keys do
    let wa := (a.find? (·.1 == k)).map Prod.snd |>.getD {}
    let wb := (b.find? (·.1 == k)).map Prod.snd |>.getD {}
    out := out.push (k, joinArenaSummary wa wb)
  return out

private def joinSlotSummaries (a b : Array (ArenaSlot × ArenaValSummary)) :
    Array (ArenaSlot × ArenaValSummary) := Id.run do
  let mut out := a
  for (slot, wb) in b do
    if out.any (fun (k, _) => k == slot) then
      out := out.map fun (k, cur) => if k == slot then (k, joinArenaSummary cur wb) else (k, cur)
    else
      out := out.push (slot, wb)
  return out

private def stmtListHasEpochBumpAux (epochBumpBindings : Array String) : Nat → List Stmt → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | fuel + 1, s :: rest =>
      let here := match s with
        | .letVar b _ => epochBumpBindings.contains b
        | .ite _ y n =>
            stmtListHasEpochBumpAux epochBumpBindings fuel y ||
            stmtListHasEpochBumpAux epochBumpBindings fuel n
        | .forEach _ _ b | .forEachSetBit _ _ b | .forEachWhile _ _ _ b | .unsafeBlock _ b =>
            stmtListHasEpochBumpAux epochBumpBindings fuel b
        | .matchAdt _ _ branches =>
            branches.any fun (_, _, b) => stmtListHasEpochBumpAux epochBumpBindings fuel b
        | _ => false
      here || stmtListHasEpochBumpAux epochBumpBindings fuel rest

private def flowArenaSummariesAux (allBindings : List (String × Expr))
    (varOrigins : Array (String × Array ArenaSlot))
    (storeSites : Array (Expr × Expr))
    (isolatedCaps : Array (String × Nat))
    (rewindPairs : Array (String × String))
    (below32Vars boolParams epochBumpBindings : Array String) :
    Nat → ArenaSummaryState → List Stmt → ArenaSummaryState
  | 0, st, _ => { st with escaped := true }
  | _ + 1, st, [] => st
  | fuel + 1, st, s :: rest =>
      let eval (cur : ArenaSummaryState) (e : Expr) : ArenaValSummary :=
        evalArenaSummaryAux allBindings varOrigins storeSites isolatedCaps rewindPairs
          below32Vars boolParams cur.varSummaries cur.slotSummaries
          cur.varUpperBounds cur.nonZeroKeys cur.hasUnknownRawStore
          cur.currentEpoch 128 e
      let checkE (cur : ArenaSummaryState) (e : Expr) : Bool := (eval cur e).invalid
      let leakE (cur : ArenaSummaryState) (e : Expr) : Bool :=
        let w := eval cur e
        w.invalid || w.mayPtr
      let getOrigs (e : Expr) : Array ArenaSlot :=
        exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs 64 e
      let updateUpperOnBind (cur : ArenaSummaryState) (b : String) (rhs : Expr) : ArenaSummaryState :=
        let bk : ArenaBoundKey := (false, b)
        let strippedUpper := cur.varUpperBounds.filter (·.1 != bk)
        let nextUpper := match exprUpperBoundAux cur.varUpperBounds cur.nonZeroKeys 32 rhs with
          | some ub => strippedUpper.push (bk, ub)
          | none => strippedUpper
        let nextNz :=
          let baseNz := cur.nonZeroKeys.filter (· != bk)
          match rhs with
          | .literal k => if k > 0 then baseNz.push bk else baseNz
          | _ =>
              if (arenaBoundKey rhs).any cur.nonZeroKeys.contains then baseNz.push bk
              else baseNz
        let cleanedBoolUpper := cur.boolUpperBounds.filterMap fun (k, tb, fb) =>
          if k == b then none
          else
            let tb' := tb.filter (·.1 != bk)
            let fb' := fb.filter (·.1 != bk)
            if tb'.isEmpty && fb'.isEmpty then none else some (k, tb', fb')
        let (rhsTb, rhsFb) :=
          condUpperBoundsAux cur.varUpperBounds cur.nonZeroKeys cleanedBoolUpper 32 rhs
        let nextBoolUpper :=
          if !rhsTb.isEmpty || !rhsFb.isEmpty then
            cleanedBoolUpper.push (b, rhsTb, rhsFb)
          else cleanedBoolUpper
        let baseCopies := cur.boolCopies.filter fun (dst, src) => dst != b && src != b
        let nextCopies := match rhs with
          | .localVar r =>
              let trans := baseCopies.filterMap fun (dst, src) =>
                if dst == r then some (b, src) else none
              mergeStringPairs (baseCopies.push (b, r)) trans
          | _ => baseCopies
        { cur with
          varUpperBounds := nextUpper
          nonZeroKeys := nextNz
          boolUpperBounds := nextBoolUpper
          boolCopies := nextCopies }
      let st1 : ArenaSummaryState := match s with
        | .letVar b rhs =>
            let stPre :=
              if epochBumpBindings.contains b && st.currentEpoch.isSome then
                { st with currentEpoch := some st.nextEpochId, nextEpochId := st.nextEpochId + 1 }
              else st
            let rw := eval stPre rhs
            let nextVars := (stPre.varSummaries.filter (·.1 != b)).push (b, rw)
            let stUb := updateUpperOnBind stPre b rhs
            { stUb with varSummaries := nextVars, escaped := stPre.escaped || rw.invalid }
        | .assignVar b rhs =>
            let rw := eval st rhs
            let nextVars := (st.varSummaries.filter (·.1 != b)).push (b, rw)
            let stUb := updateUpperOnBind st b rhs
            { stUb with varSummaries := nextVars, escaped := st.escaped || rw.invalid }
        | .require e _ =>
            let mergeBk (xs ys : Array ArenaBoundKey) : Array ArenaBoundKey :=
              ys.foldl (fun acc x => if acc.contains x then acc else acc.push x) xs
            let (tUb, _) := condUpperBoundsAux st.varUpperBounds st.nonZeroKeys st.boolUpperBounds 32 e
            let (tNz, _) := condNonZeroKeys e
            { st with
              varUpperBounds := mergeMinBounds st.varUpperBounds tUb
              nonZeroKeys := mergeBk st.nonZeroKeys tNz
              escaped := st.escaped || checkE st e }
        | .mstore (.literal off) val =>
            let bad := checkE st val
            if off < 0x80 then
              { st with escaped := st.escaped || bad }
            else
              let nextUnk := st.hasUnknownRawStore || leakE st val
              { st with hasUnknownRawStore := nextUnk, escaped := st.escaped || bad }
        | .mstore addr val =>
            let wa := eval st addr
            let wv := eval st val
            let bad := wa.invalid || wv.invalid
            let sOrigs := getOrigs addr
            if sOrigs.isEmpty then
              let nextUnk := st.hasUnknownRawStore || wv.mayPtr || wv.invalid
              { st with hasUnknownRawStore := nextUnk, escaped := st.escaped || bad }
            else
              let added := sOrigs.map fun slot => (slot, wv)
              let nextSlots := joinSlotSummaries st.slotSummaries added
              { st with slotSummaries := nextSlots, escaped := st.escaped || bad }
        | .calldatacopy a b c =>
            let bad := checkE st a || checkE st b || checkE st c
            let dOrigs := getOrigs a
            let lenOpt := evalConstCapAux #[] 16 c
            let nextSlots :=
              if dOrigs.isEmpty then
                st.slotSummaries.map fun (sSlot, sSum) =>
                  if sSum.mayPtr then (sSlot, { invalid := true }) else (sSlot, sSum)
              else
                st.slotSummaries.map fun (sSlot, sSum) =>
                  let overlaps := dOrigs.any fun (do1, _) =>
                    slotsMayOverlap isolatedCaps rewindPairs (do1, none) sSlot
                  if !overlaps then (sSlot, sSum)
                  else
                    let fullyCovers := match dOrigs.toList, sSlot, lenOpt with
                      | [(do1, some dOff)], (so, some sOff), some k =>
                          do1 == so && dOff ≤ sOff && sOff + 32 ≤ dOff + k
                      | _, _, _ => false
                    if fullyCovers then (sSlot, joinArenaSummary sSum { mayZero := true })
                    else if sSum.mayPtr then (sSlot, { invalid := true })
                    else (sSlot, joinArenaSummary sSum { mayZero := true })
            { st with slotSummaries := nextSlots, escaped := st.escaped || bad }
        | .returndataCopy a b c =>
            let bad := checkE st a || checkE st b || checkE st c
            { st with escaped := st.escaped || bad }
        | .return e | .returnCodeData e | .panicCode e | .setStorage _ e
        | .setStorageAddr _ e | .setImmutable _ e | .setStorageWord _ _ e
        | .storageArrayPush _ e =>
            { st with escaped := st.escaped || leakE st e }
        | .returnValues es | .emit _ es | .ecm _ es | .revertError _ es
        | .internalCall _ es | .internalCallAssign _ _ es
        | .externalCallBind _ _ es | .tryExternalCallBind _ _ _ es =>
            { st with escaped := st.escaped || es.any (leakE st) }
        | .rawLog topics a b =>
            { st with escaped := st.escaped || topics.any (leakE st) || leakE st a || leakE st b }
        | .requireError cond _ args =>
            let mergeBk (xs ys : Array ArenaBoundKey) : Array ArenaBoundKey :=
              ys.foldl (fun acc x => if acc.contains x then acc else acc.push x) xs
            let bad := checkE st cond || args.any (leakE st)
            let (tUb, _) := condUpperBoundsAux st.varUpperBounds st.nonZeroKeys st.boolUpperBounds 32 cond
            let (tNz, _) := condNonZeroKeys cond
            { st with
              varUpperBounds := mergeMinBounds st.varUpperBounds tUb
              nonZeroKeys := mergeBk st.nonZeroKeys tNz
              escaped := st.escaped || bad }
        | .tstore a b | .revertMemory a b =>
            { st with escaped := st.escaped || leakE st a || leakE st b }
        | .setMapping _ k v | .setMappingUint _ k v | .setStorageArrayElement _ k v =>
            { st with escaped := st.escaped || leakE st k || leakE st v }
        | .setMappingWord _ k _ v | .setMappingPackedWord _ k _ _ v | .setStructMember _ k _ v =>
            { st with escaped := st.escaped || leakE st k || leakE st v }
        | .setMappingChain _ ks v =>
            { st with escaped := st.escaped || ks.any (leakE st) || leakE st v }
        | .setMapping2 _ k1 k2 v =>
            { st with escaped := st.escaped || leakE st k1 || leakE st k2 || leakE st v }
        | .setMapping2Word _ k1 k2 _ v | .setStructMember2 _ k1 k2 _ v =>
            { st with escaped := st.escaped || leakE st k1 || leakE st k2 || leakE st v }
        | .ite cond yes no =>
            let mergeBk (xs ys : Array ArenaBoundKey) : Array ArenaBoundKey :=
              ys.foldl (fun acc x => if acc.contains x then acc else acc.push x) xs
            let badC := checkE st cond
            let (tUb, fUb) :=
              condUpperBoundsAux st.varUpperBounds st.nonZeroKeys st.boolUpperBounds 32 cond
            let (tNz, fNz) := condNonZeroKeys cond
            let yesEntry :=
              { st with
                varUpperBounds := mergeMinBounds st.varUpperBounds tUb
                nonZeroKeys := mergeBk st.nonZeroKeys tNz
                escaped := false }
            let rYes := flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps
              rewindPairs below32Vars boolParams epochBumpBindings fuel yesEntry yes
            let noEntry :=
              { st with
                varUpperBounds := mergeMinBounds st.varUpperBounds fUb
                nonZeroKeys := mergeBk st.nonZeroKeys fNz
                nextEpochId := rYes.nextEpochId
                escaped := false }
            let rNo := flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps
              rewindPairs below32Vars boolParams epochBumpBindings fuel noEntry no
            let yesTerm := stmtListAlwaysTerminatesAux 256 yes
            let noTerm := stmtListAlwaysTerminatesAux 256 no
            let esc := st.escaped || badC || rYes.escaped || rNo.escaped
            if yesTerm && !noTerm then
              { rNo with escaped := esc }
            else if noTerm && !yesTerm then
              { rYes with nextEpochId := rNo.nextEpochId, escaped := esc }
            else
              let condAliases : Array String := match cond with
                | .localVar cv =>
                    #[cv] ++ st.boolCopies.filterMap fun (dst, src) =>
                      if src == cv then some dst else none
                | _ => #[]
              let yesAsgn := stmtAssignedVarNamesAux 128 yes
              let noAsgn := stmtAssignedVarNamesAux 128 no
              let joinedEp := if rYes.currentEpoch == rNo.currentEpoch then rYes.currentEpoch else none
              { varSummaries := joinVarSummaries rYes.varSummaries rNo.varSummaries
                slotSummaries := joinSlotSummaries rYes.slotSummaries rNo.slotSummaries
                varUpperBounds := intersectMaxBounds rYes.varUpperBounds rNo.varUpperBounds
                nonZeroKeys := rYes.nonZeroKeys.filter rNo.nonZeroKeys.contains
                boolUpperBounds := joinBoolUpperBounds condAliases tUb fUb yesAsgn noAsgn
                  yes.isEmpty no.isEmpty rYes.boolUpperBounds rNo.boolUpperBounds
                boolCopies := rYes.boolCopies.filter rNo.boolCopies.contains
                hasUnknownRawStore := rYes.hasUnknownRawStore || rNo.hasUnknownRawStore
                currentEpoch := joinedEp
                nextEpochId := rNo.nextEpochId
                escaped := esc }
        | .forEach loopVar cnt body | .forEachSetBit loopVar cnt body =>
            let isSetBit := match s with | .forEachSetBit _ _ _ => true | _ => false
            let cntUb? := exprUpperBoundAux st.varUpperBounds st.nonZeroKeys 32 cnt
            let bodyAsgn := stmtAssignedVarNamesAux 128 body
            let invUb0 := st.varUpperBounds.filter fun ((isP, vn), _) =>
              isP || !bodyAsgn.contains vn
            let invUb :=
              if isSetBit then mergeMinBounds invUb0 #[((false, loopVar), 255)]
              else match cntUb? with
                | some u => mergeMinBounds invUb0 #[((false, loopVar), if u == 0 then 0 else u - 1)]
                | none => invUb0
            let invNz := st.nonZeroKeys.filter fun (isP, vn) =>
              isP || !bodyAsgn.contains vn
            let hasBump := stmtListHasEpochBumpAux epochBumpBindings 128 body
            let loopEp := if hasBump then none else st.currentEpoch
            let (inv, converged) := Id.run do
              let mut cur :=
                { st with
                  varUpperBounds := invUb, nonZeroKeys := invNz,
                  boolUpperBounds := #[], boolCopies := #[],
                  currentEpoch := loopEp, escaped := false }
              let mut conv := false
              let maxIter := 4 * (allBindings.length + storeSites.size + 4)
              for _ in [:maxIter] do
                let r := flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps
                  rewindPairs below32Vars boolParams epochBumpBindings fuel
                  { cur with
                    varUpperBounds := invUb, nonZeroKeys := invNz,
                    boolUpperBounds := #[], boolCopies := #[],
                    currentEpoch := loopEp, escaped := false } body
                let nv := joinVarSummaries cur.varSummaries r.varSummaries
                let ns := joinSlotSummaries cur.slotSummaries r.slotSummaries
                let nu := cur.hasUnknownRawStore || r.hasUnknownRawStore
                if nv == cur.varSummaries && ns == cur.slotSummaries && nu == cur.hasUnknownRawStore then
                  conv := true
                  break
                cur := { cur with varSummaries := nv, slotSummaries := ns, hasUnknownRawStore := nu }
              return (cur, conv)
            let rCheck := flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps
              rewindPairs below32Vars boolParams epochBumpBindings fuel inv body
            let esc := st.escaped || !converged || leakE inv cnt || rCheck.escaped
            let afterEp := if hasBump then some st.nextEpochId else st.currentEpoch
            let afterNext := if hasBump then st.nextEpochId + 1 else st.nextEpochId
            { inv with
              varUpperBounds := invUb0, nonZeroKeys := invNz,
              boolUpperBounds := #[], boolCopies := #[],
              currentEpoch := afterEp, nextEpochId := afterNext, escaped := esc }
        | .forEachWhile loopVar cnt cond body =>
            let cntUb? := exprUpperBoundAux st.varUpperBounds st.nonZeroKeys 32 cnt
            let bodyAsgn := stmtAssignedVarNamesAux 128 body
            let invUb0 := st.varUpperBounds.filter fun ((isP, vn), _) =>
              isP || !bodyAsgn.contains vn
            let invUb1 := match cntUb? with
              | some u => mergeMinBounds invUb0 #[((false, loopVar), if u == 0 then 0 else u - 1)]
              | none => invUb0
            let invNz := st.nonZeroKeys.filter fun (isP, vn) =>
              isP || !bodyAsgn.contains vn
            let entryUb := mergeMinBounds invUb1 (condUpperBoundsAux invUb1 invNz #[] 32 cond).1
            let hasBump := stmtListHasEpochBumpAux epochBumpBindings 128 body
            let loopEp := if hasBump then none else st.currentEpoch
            let (inv, converged) := Id.run do
              let mut cur :=
                { st with
                  varUpperBounds := entryUb, nonZeroKeys := invNz,
                  boolUpperBounds := #[], boolCopies := #[],
                  currentEpoch := loopEp, escaped := false }
              let mut conv := false
              let maxIter := 4 * (allBindings.length + storeSites.size + 4)
              for _ in [:maxIter] do
                let r := flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps
                  rewindPairs below32Vars boolParams epochBumpBindings fuel
                  { cur with
                    varUpperBounds := entryUb, nonZeroKeys := invNz,
                    boolUpperBounds := #[], boolCopies := #[],
                    currentEpoch := loopEp, escaped := false } body
                let nv := joinVarSummaries cur.varSummaries r.varSummaries
                let ns := joinSlotSummaries cur.slotSummaries r.slotSummaries
                let nu := cur.hasUnknownRawStore || r.hasUnknownRawStore
                if nv == cur.varSummaries && ns == cur.slotSummaries && nu == cur.hasUnknownRawStore then
                  conv := true
                  break
                cur := { cur with varSummaries := nv, slotSummaries := ns, hasUnknownRawStore := nu }
              return (cur, conv)
            let rCheck := flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps
              rewindPairs below32Vars boolParams epochBumpBindings fuel inv body
            let esc := st.escaped || !converged || leakE inv cnt || checkE inv cond || rCheck.escaped
            let afterEp := if hasBump then some st.nextEpochId else st.currentEpoch
            let afterNext := if hasBump then st.nextEpochId + 1 else st.nextEpochId
            { inv with
              varUpperBounds := invUb0, nonZeroKeys := invNz,
              boolUpperBounds := #[], boolCopies := #[],
              currentEpoch := afterEp, nextEpochId := afterNext, escaped := esc }
        | .unsafeBlock _ body =>
            flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps rewindPairs
              below32Vars boolParams epochBumpBindings fuel st body
        | .matchAdt scr _ branches =>
            let badScr := match st.varSummaries.find? (·.1 == scr) with
              | some (_, w) => w.invalid || w.mayPtr
              | none => false
            if branches.isEmpty then
              { st with escaped := st.escaped || badScr }
            else
              let (rs, finalNext) := branches.foldl (fun (acc, nxt) (_, _, b) =>
                let r := flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps
                  rewindPairs below32Vars boolParams epochBumpBindings fuel
                  { st with nextEpochId := nxt, escaped := false } b
                (acc.push r, r.nextEpochId)) (#[], st.nextEpochId)
              let r0 := rs[0]!
              let joined := rs.foldl (fun acc r =>
                { varSummaries := joinVarSummaries acc.varSummaries r.varSummaries
                  slotSummaries := joinSlotSummaries acc.slotSummaries r.slotSummaries
                  varUpperBounds := intersectMaxBounds acc.varUpperBounds r.varUpperBounds
                  nonZeroKeys := acc.nonZeroKeys.filter r.nonZeroKeys.contains
                  boolUpperBounds := #[]
                  boolCopies := #[]
                  hasUnknownRawStore := acc.hasUnknownRawStore || r.hasUnknownRawStore
                  currentEpoch := if acc.currentEpoch == r.currentEpoch then acc.currentEpoch else none
                  nextEpochId := finalNext
                  escaped := acc.escaped || r.escaped })
                { r0 with
                  boolUpperBounds := #[], boolCopies := #[],
                  nextEpochId := finalNext, escaped := st.escaped || badScr || r0.escaped }
              joined
        | _ => st
      flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps rewindPairs
        below32Vars boolParams epochBumpBindings fuel st1 rest

/-- Verify provenance, must-non-null initialization ordering, bounded offsets/lengths, scalarized
`Struct memory` epoch/rewind isolation, event/buffer linear-memory isolation, and unconditional
`0x40` translation invariance of every inline-assembly scratch-memory arena operation recorded in
`arenaState.sites` for `body`. -/
def checkYulArenaSites (body : Array Stmt) : M Unit := do
  let env ← get
  let sites := env.arenaState.sites
  let some site0 := sites[0]? | return
  let fpReadBindings := sites.filterMap fun s =>
    match s.kind with
    | .freePointerRead b => some b
    | _ => none
  let allowedFpLoads := mergeStringArrays fpReadBindings env.yulFreePointerBindings
  let hasConflictingHighLevelMemory :=
    env.arenaState.usedScopedHighLevelMemory ||
    !env.byteBuffers.isEmpty ||
    !env.stringBuffers.isEmpty ||
    !env.newBytesLocals.isEmpty ||
    !env.shortStringBuffers.isEmpty ||
    env.usedBytesMemberStruct ||
    env.allocatingBytesMember ||
    !env.fixedMemArrays.isEmpty ||
    !env.nestedMemArrays.isEmpty ||
    !env.snapshots.isEmpty ||
    (env.scalarArrays.toList.any fun (_, a) => a.inMemory) ||
    (env.calldataBytes.toList.any fun (_, cb) => cb.inMemory) ||
    (env.mems.toList.any fun (_, m) => !m.calldataLocation) ||
    (env.abiElements.toList.any fun (_, ae) => ae.inMemory) ||
    env.rootDynamicBytesReturn.isSome ||
    env.rootDynamicStructReturn.isSome ||
    env.rootDynamicTupleReturn.isSome ||
    env.rootStructArrayReturn.isSome ||
    env.rootNestedArrayReturn.isSome ||
    env.rootMsgDataReturn ||
    env.rootFixedArrayReturn.isSome ||
    stmtListRequiresFreePointerInit body.toList ||
    stmtListHasNonArenaFreePointerLoadAux allowedFpLoads 4096 body.toList
  if hasConflictingHighLevelMemory then
    withSavedSite site0.file site0.stack do
      failAt site0.node
        "inline-assembly scratch memory arena cannot be combined with high-level memory buffers or ABI allocations in the same root"
  let flatAllocs := env.arenaState.flatStructAllocs
  let epochBumpBindings := flatAllocs.foldl (fun acc (startB, ms) =>
    let acc1 := if acc.contains startB then acc else acc.push startB
    match ms.back? with
    | some lastB => if acc1.contains lastB then acc1 else acc1.push lastB
    | none => acc1) #[]
  let allBindings := body.toList.flatMap stmtBindings
  let storeSites := collectArenaStoreSitesAux 4096 body.toList
  let rewindScan := scanArenaRewindsAux epochBumpBindings 4096 {} body.toList
  let rewindPairs := rewindScan.rewindPairs
  let isolatedCaps := rewindScan.isolatedCaps
  let varOrigins := computeArenaOrigins allBindings storeSites isolatedCaps rewindPairs
  let (_, arenaBindings) := computeArenaBindingsFull allBindings varOrigins storeSites
    isolatedCaps rewindPairs
  let cdsBindings := computeCalldataSizeBindings allBindings
  let mut initUpperBounds : Array (ArenaBoundKey × Nat) := #[]
  let narrowBound? : ParamType → Option Nat
    | .bool => some 1
    | .uint8 => some 255
    | .uint16 => some 65535
    | .uintN bits => if bits ≤ 16 then some (2 ^ bits - 1) else none
    | _ => none
  for (id, expression) in env.values do
    if let some ty := env.scalarTy.find? id then
      if let some ub := narrowBound? ty then
        if let .param p := expression then
          initUpperBounds := mergeMinBounds initUpperBounds #[((true, p), ub)]
        if let some rawB := env.rawBindings.find? id then
          initUpperBounds := mergeMinBounds initUpperBounds #[((false, rawB), ub)]
  let flow := collectUnseededArenaOpsAux arenaBindings env.yulFreePointerBindings epochBumpBindings
    allBindings varOrigins storeSites isolatedCaps rewindPairs 4096
    { varUpperBounds := initUpperBounds } body.toList
  for site in sites do
    withSavedSite site.file site.stack do
      match site.kind with
      | .freePointerRead _ => pure ()
      | .freePointerWrite op =>
          unless !flow.exhausted && exprIsArenaPtr arenaBindings op && !flow.unseededKeys.contains (arenaOpKey op) do
            failAt site.node "inline assembly must restore the free-memory pointer at 0x40 before it ends"
      | .computedMload op =>
          unless !flow.exhausted && exprIsArenaPtr arenaBindings op && !flow.unseededKeys.contains (arenaOpKey op) do
            failAt site.node "unsupported Yul builtin mload"
      | .computedMstore op =>
          unless !flow.exhausted && exprIsArenaPtr arenaBindings op && !flow.unseededKeys.contains (arenaOpKey op) do
            failAt site.node "Yul mstore requires a fixed address below 0x80"
      | .zeroFillCalldatacopy dstOp srcOp lenOp srcNode =>
          let validSrc := match srcOp with
            | .calldatasize => true
            | .localVar b => cdsBindings.contains b
            | _ => false
          unless validSrc do
            failAt srcNode "Yul calldatacopy source offset must be calldatasize()"
          unless !flow.exhausted && exprIsArenaPtr arenaBindings dstOp && !flow.unseededKeys.contains (arenaOpKey dstOp) do
            failAt site.node "Yul calldatacopy destination must be an arena pointer derived from mload(0x40)"
          unless !flow.badLenKeys.contains (arenaOpKey lenOp) do
            failAt site.node "Yul calldatacopy zero-fill length must have a proven static upper bound"
  unless !flow.exhausted && flow.unseededKeys.isEmpty && flow.badLenKeys.isEmpty do
    withSavedSite site0.file site0.stack do
      failAt site0.node "unseeded or unbounded inline-assembly arena pointer operation"
  if !flatAllocs.isEmpty then
    let sh := scanStructArenaHazardsAux flatAllocs env.arenaState.flatStructMemberVars 4096 {} body.toList
    if sh.violatedDeadStruct then
      withSavedSite site0.file site0.stack do
        failAt site0.node
          "scalarized memory struct cannot be accessed after resetting the inline-assembly scratch arena"
    if !sh.originsBeforeStruct.isEmpty then
      let checkDerefAddr (ptrExpr : Expr) (lenOpt : Option Expr) : Bool :=
        let origs := exprOriginsAux allBindings varOrigins storeSites isolatedCaps rewindPairs 64 ptrExpr
        if origs.isEmpty then false
        else
          origs.all fun (o, off?) =>
            if !sh.originsBeforeStruct.contains o then true
            else if sh.rewoundBeforeStruct.contains o then false
            else
              match isolatedCaps.find? (·.1 == o), off?, lenOpt with
              | some (_, cap), some off, none => off + 32 ≤ cap
              | some (_, cap), some off, some lenE =>
                  match evalConstCapAux #[] 16 lenE with
                  | some k => off + k ≤ cap
                  | none => false
              | _, _, _ => false
      let hasBadDeref := Stmt.anyDeepList (fun s =>
        let badLoad := s.directMetadata.subexpressions.any fun e =>
          e.anyDeep fun
            | .mload (.literal _) => false
            | .mload a => !checkDerefAddr a none
            | _ => false
        let badWrite := match s with
          | .mstore (.literal _) _ => false
          | .mstore a _ => !checkDerefAddr a none
          | .calldatacopy dst _ len => !checkDerefAddr dst (some len)
          | _ => false
        badLoad || badWrite) body.toList
      if hasBadDeref then
        withSavedSite site0.file site0.stack do
          failAt site0.node
            "inline-assembly scratch memory arena access before a memory struct allocation requires a statically bounded region"
  let mut boolParams : Array String := #[]
  for (id, expression) in env.values do
    if let .param p := expression then
      if !boolParams.contains p && env.scalarTy.find? id == some ParamType.bool then
        boolParams := boolParams.push p
  let below32Vars := computeBelow32Vars allBindings boolParams
  let initSummary : ArenaSummaryState :=
    { varSummaries := allowedFpLoads.map fun b => (b, { mayPtr := true, ptrEpoch := some 0 })
      varUpperBounds := initUpperBounds }
  let sumFlow := flowArenaSummariesAux allBindings varOrigins storeSites isolatedCaps rewindPairs
    below32Vars boolParams epochBumpBindings 4096 initSummary body.toList
  if sumFlow.escaped then
    withSavedSite site0.file site0.stack do
      failAt site0.node
        "raw free-memory pointer value cannot escape or be compared to a fixed address"

def bitsOf (ty : String) : Option Nat :=
  if ty == "uint256" || ty == "uint" then some 256
  else if ty == "bytes32" then some 256
  else if ty == "address" || ty == "address payable" || (ty.startsWith "contract " && !ty.contains '[') then some 160
  else if ty.startsWith "enum " && !ty.contains '[' then some 8
  else if ty.startsWith "uint" then (ty.drop 4).toNat?
  else none

def signedBitsOf (ty : String) : Option Nat :=
  if ty == "int256" || ty == "int" then some 256
  else if ty.startsWith "int" && !ty.startsWith "int_const" then
    match (ty.drop 3).toNat? with
    | some n => if 8 ≤ n && n ≤ 256 && n % 8 == 0 then some n else none
    | none => none
  else none

def paramType (ty : String) : Option ParamType :=
  match ty with
  | "uint256" | "uint" => some .uint256
  | "int256" | "int" => some .int256
  | "address" | "address payable" => some .address
  | "bytes32" => some .bytes32
  | "bytes4" => some (.bytesN 4)
  | "bytes1" => some (.bytesN 1)
  | "bool" => some .bool
  | _ =>
      if ty.startsWith "contract " && !ty.contains '[' then some .address
      else if ty.startsWith "enum " && !ty.contains '[' then some (.uintN 8)
      else match signedBitsOf ty with
      | some n => if n < 256 then some (.intN n) else some .int256
      | none =>
          match bitsOf ty with
          | some n => if n != 256 && ty.startsWith "uint" then some (.uintN n) else none
          | none => none

def fixedBytesWidth? (ty : String) : Option Nat := do
  guard (ty.startsWith "bytes")
  let w ← (ty.drop 5).toNat?
  guard (1 ≤ w && w ≤ 32)
  some w

def localParamType (ty : String) : Option ParamType :=
  match paramType ty with
  | some p => some p
  | none =>
      match fixedBytesWidth? ty with
      | some 32 => some .bytes32
      | some w => some (.bytesN w)
      | none => none

def scalarArrayElement? (ty : String) : Option (String × ParamType × SolidityAbi.ScalarKind) := do
  let ty := if ty.endsWith " calldata" then (ty.dropEnd 9).toString
    else if ty.endsWith " memory" then (ty.dropEnd 7).toString
    else if ty.endsWith " storage ref" then (ty.dropEnd 12).toString
    else if ty.endsWith " storage pointer" then (ty.dropEnd 16).toString
    else ty
  unless ty.endsWith "[]" do none
  let elemStr := (ty.dropEnd 2).toString
  if elemStr.contains '[' || elemStr == "bytes" || elemStr == "string" || elemStr.startsWith "enum " then
    none
  else
    let pty ← paramType elemStr
    let kind? : Option SolidityAbi.ScalarKind :=
      if elemStr == "address" || elemStr == "address payable" || elemStr.startsWith "contract " then
        some .address
      else if elemStr == "bool" then
        some .bool
      else if elemStr == "bytes32" || elemStr == "bytes4" || elemStr == "int256" || elemStr == "int" then
        some .bytes32
      else if elemStr == "uint" || elemStr == "uint256" then
        some (.uint ⟨31, by decide⟩)
      else if elemStr.startsWith "uint" then
        match (elemStr.drop 4).toNat? with
        | some width =>
            if 8 ≤ width && width ≤ 256 && width % 8 == 0 then
              let bytes := width / 8 - 1
              if hb : bytes < 32 then some (.uint ⟨bytes, hb⟩) else none
            else none
        | none => none
      else none
    let kind ← kind?
    some (elemStr, pty, kind)

/-- `T[N]` / `T[N] memory` with a positive literal length `N` and a scalar
element `T` accepted by `scalarArrayElement?` (except `bytes4`, whose ABI
validation differs): the element string, model type, ABI kind and length. -/
def fixedMemArrayType? (ty : String) :
    Option (String × ParamType × SolidityAbi.ScalarKind × Nat) := do
  let ty := if ty.endsWith " memory" then (ty.dropEnd 7).toString else ty
  unless ty.endsWith "]" do none
  let [elemStr, suffix] := ty.splitOn "[" | none
  let length ← (suffix.dropEnd 1).toString.toNat?
  unless length > 0 do none
  let (elem, pty, kind) ← scalarArrayElement? (elemStr ++ "[]")
  if elem == "bytes4" then none
  some (elem, pty, kind, length)

/-- `T[][]` / `T[] memory[] memory` with a scalar inner element `T` accepted by
`scalarArrayElement?` or a narrow signed integer (`int8`..`int248`). -/
def nestedMemArrayType? (ty : String) : Option (String × ParamType × SolidityAbi.ScalarKind) := do
  -- solc spells the memory type `T[] memory[] memory`.
  let ty := ty.replace " memory" ""
  unless ty.endsWith "[][]" do none
  let inner := (ty.dropEnd 2).toString
  if let some res := scalarArrayElement? inner then
    some res
  else
    let elemStr := (inner.dropEnd 2).toString
    if elemStr.startsWith "int" && elemStr != "int" && elemStr != "int256" then
      let width ← (elemStr.drop 3).toString.toNat?
      if 8 ≤ width && width < 256 && width % 8 == 0 then
        let bytes := width / 8 - 1
        if hb : bytes < 32 then
          let pty ← paramType elemStr
          some (elemStr, pty, .int ⟨bytes, hb⟩)
        else none
      else none
    else none

def resolveEnumMembers (j : Json) (ty : String) : M (Array String) := do
  let env ← get
  let byRef? : Option (Array String) :=
    match (field? j "typeName").bind (fun tn => (field? tn "referencedDeclaration").bind (fun v => v.getNat?.toOption)) with
    | some eid => env.enums.find? eid
    | none =>
        match (field? j "referencedDeclaration").bind (fun v => v.getNat?.toOption) with
        | some eid => env.enums.find? eid
        | none =>
            match (field? j "expression").bind (fun ex => (field? ex "referencedDeclaration").bind (fun v => v.getNat?.toOption)) with
            | some eid => env.enums.find? eid
            | none => (env.enumByType.find? ty).map Prod.snd
  let some ms := byRef?.orElse (fun _ => (env.enumByType.find? ty).map Prod.snd)
    | failAt j s!"unresolved enum {ty}"
  unless !ms.isEmpty && ms.size ≤ 256 do
    failAt j s!"invalid enum member count {ms.size} for {ty}"
  pure ms

def validateEnumTypeIfNeeded (j : Json) (ty : String) : M (Option Nat) := do
  if ty.startsWith "enum " && !ty.contains '[' then
    let bound := (← resolveEnumMembers j ty).size
    if optStr j "nodeType" == some "VariableDeclaration" then
      if let some id := (field? j "id").bind (·.getNat?.toOption) then
        modify fun e => { e with enumBounds := e.enumBounds.insert id bound }
    pure (some bound)
  else
    pure none

/-- Resolve the actual CompilationModel parameter type, including projected
struct members. A helper's Solidity return type need not be the type of the
root parameter expression that survives inlining. -/
def rootParamType? (env : Env) (name : String) : Option ParamType := do
  for (id, expression) in env.values do
    match expression with
    | .param candidate =>
        if candidate == name then
          if let some ty := env.scalarTy.find? id then return ty
    | _ => pure ()
  for (_, memory) in env.mems do
    for idx in [:memory.members.size] do
      let (member, ty) := memory.members[idx]!
      if s!"{memory.param}_{member}" == name || s!"{memory.param}_{idx}" == name then
        return ← paramType ty
  none

partial def publicVarGetterParamTypes (typeName : Json) : M (Array (String × Json) × Json) := do
  match ← mKind typeName with
  | "Mapping" =>
      let kNode ← mField typeName "keyType"
      let kTy ← liftM (typeString kNode)
      let vNode ← mField typeName "valueType"
      let (rest, leaf) ← publicVarGetterParamTypes vNode
      return (#[(kTy, kNode)] ++ rest, leaf)
  | "ArrayTypeName" =>
      let bNode ← mField typeName "baseType"
      let (rest, leaf) ← publicVarGetterParamTypes bNode
      return (#[("uint256", typeName)] ++ rest, leaf)
  | _ =>
      return (#[], typeName)

private partial def inlineAssemblyBlocks : Json → Array Json
  | j@(.obj fields) =>
      if optStr j "nodeType" == some "InlineAssembly" then #[j]
      else fields.foldl (fun found _ v => found ++ inlineAssemblyBlocks v) #[]
  | .arr xs => xs.foldl (fun found v => found ++ inlineAssemblyBlocks v) #[]
  | _ => #[]

/-- `VariableDeclaration` nodes below `j` (parameters, returns and locals), by id. -/
private partial def variableDeclarations (acc : RBMap Nat Json compare) :
    Json → RBMap Nat Json compare
  | j@(.obj fields) =>
      let acc := match optStr j "nodeType", (field? j "id").bind (·.getNat?.toOption) with
        | some "VariableDeclaration", some id => acc.insert id j
        | _, _ => acc
      fields.foldl (fun acc _ v => variableDeclarations acc v) acc
  | .arr xs => xs.foldl variableDeclarations acc
  | _ => acc

private partial def yulHasTransientOp : Json → Bool
  | j@(.obj fields) =>
      let own := optStr j "nodeType" == some "YulFunctionCall" &&
        match (field? j "functionName").bind (optStr · "name") with
        | some "tload" | some "tstore" => true
        | _ => false
      own || fields.foldl (fun found _ v => found || yulHasTransientOp v) false
  | .arr xs => xs.any yulHasTransientOp
  | _ => false

private partial def yulTransientGuardExpr : Json → Bool
  | j@(.obj _) =>
      match optStr j "nodeType" with
      | some "YulLiteral" | some "YulIdentifier" => true
      | some "YulFunctionCall" =>
          match (field? j "functionName").bind (optStr · "name"), field? j "arguments" with
          | some "tload", some (.arr #[a]) => yulTransientGuardExpr a
          | some "iszero", some (.arr #[a]) => yulTransientGuardExpr a
          | some "eq", some (.arr #[a, b]) =>
              yulTransientGuardExpr a && yulTransientGuardExpr b
          | _, _ => false
      | _ => false
  | _ => false

private def yulZeroLiteral (j : Json) : Bool :=
  optStr j "nodeType" == some "YulLiteral" &&
    ((optStr j "value").bind fun raw =>
      Compiler.Hex.parseHexNat? raw <|> raw.toNat?) == some 0

private partial def yulTransientGuardStmt : Json → Bool
  | j@(.obj _) =>
      match optStr j "nodeType" with
      | some "YulVariableDeclaration" =>
          match (field? j "value").filter (!·.isNull) with
          | some v => yulTransientGuardExpr v
          | none => true
      | some "YulAssignment" =>
          match field? j "value" with
          | some v => yulTransientGuardExpr v && yulHasTransientOp v
          | none => false
      | some "YulExpressionStatement" =>
          match field? j "expression" with
          | some e =>
              optStr e "nodeType" == some "YulFunctionCall" &&
                match (field? e "functionName").bind (optStr · "name"),
                    field? e "arguments" with
                | some "tstore", some (.arr #[a, b]) =>
                    yulTransientGuardExpr a && yulTransientGuardExpr b
                | some "mstore", some (.arr #[a, b]) =>
                    yulZeroLiteral a && yulTransientGuardExpr b
                | some "revert", some (.arr #[a, b]) =>
                    optStr a "nodeType" == some "YulLiteral" &&
                      optStr b "nodeType" == some "YulLiteral"
                | _, _ => false
          | none => false
      | some "YulIf" =>
          match field? j "condition", field? j "body" with
          | some c, some b =>
              yulTransientGuardExpr c && optStr b "nodeType" == some "YulBlock" &&
                match field? b "statements" with
                | some (.arr ss) => ss.all yulTransientGuardStmt
                | _ => false
          | _, _ => false
      | _ => false
  | _ => false

private def transientGuardReference (decls : RBMap Nat Json compare) (ref : Json) : Bool :=
  let isOffset := (field? ref "isOffset").bind (·.getBool?.toOption) == some true
  let isSlot := (field? ref "isSlot").bind (·.getBool?.toOption) == some true
  !isOffset && !isSlot && (field? ref "suffix").isNone &&
    (field? ref "valueSize").bind (·.getNat?.toOption) == some 1 &&
    match (field? ref "declaration").bind (·.getNat?.toOption) with
    | none => false
    | some id =>
        match decls.find? id with
        | none => true
        | some decl => (optStr decl "storageLocation" |>.getD "default") == "default"

/-- Transient-guard `tload`/`tstore` blocks do not inspect memory pointers or stack-dirty
narrow arithmetic, so they compose with forwarded tuple lowering. -/
private def transientGuardAssembly (decls : RBMap Nat Json compare) (asm : Json) : Bool :=
  let ast := (field? asm "AST").getD .null
  let refsOk := match field? asm "externalReferences" with
    | some (.arr refs) => refs.all (transientGuardReference decls)
    | none => true
    | some _ => false
  refsOk && optStr ast "nodeType" == some "YulBlock" && yulHasTransientOp ast &&
    match field? ast "statements" with
    | some (.arr ss) => ss.all yulTransientGuardStmt
    | _ => false

/-- Forwarded tuples reject raw assembly except self-contained `tload`/`tstore` guards. -/
def rejectForwardedAssembly (decl : Json) : M Unit := do
  if (← get).forwardingBytesTuple then
    let decls := variableDeclarations RBMap.empty decl
    let body := (field? decl "body").getD decl
    if let some asmNode := (inlineAssemblyBlocks body).find? (!transientGuardAssembly decls ·) then
      failAt asmNode "inline assembly in a forwarded tuple call tree is unsupported"

/-- Yul builtins a transient-neutral block may not call: transient storage access, and
calls or creations that could run code observing or writing this contract's transient
storage in the middle of the block. -/
private def transientSensitiveYulBuiltins : List String :=
  ["tload", "tstore", "call", "callcode", "delegatecall", "staticcall", "create", "create2"]

private partial def yulCallsTransientSensitive : Json → Bool
  | j@(.obj fields) =>
      let own := optStr j "nodeType" == some "YulFunctionCall" &&
        match (field? j "functionName").bind (optStr · "name") with
        | some name => transientSensitiveYulBuiltins.contains name || name.startsWith "verbatim"
        | none => true
      own || fields.foldl (fun found _ v => found || yulCallsTransientSensitive v) false
  | .arr xs => xs.any yulCallsTransientSensitive
  | _ => false

/-- Whether one `externalReferences` entry of a block in a transient closure is
transient-neutral: a full-word (`uint256`, `int256`, `bytes32`) non-transient variable or
constant named without suffix, or the `.slot` of a local storage pointer (the namespaced
storage getter `$.slot := LOCATION`). Narrow words, where legacy and via-IR differ on
cleaning, and every reference to a transient variable stay out. -/
private def transientNeutralReference (decls stateVars : RBMap Nat Json compare)
    (ref : Json) : Bool :=
  match (field? ref "declaration").bind (·.getNat?.toOption) with
  | none => false
  | some id =>
      match decls.find? id <|> stateVars.find? id with
      | none => false
      | some decl =>
          let transient := optStr decl "mutability" == some "transient"
          let isState := (field? decl "stateVariable").bind (·.getBool?.toOption) == some true
          let ty := (field? decl "typeDescriptions").bind (optStr · "typeString")
          let isSlot := (field? ref "isSlot").bind (·.getBool?.toOption) == some true
          let isOffset := (field? ref "isOffset").bind (·.getBool?.toOption) == some true
          !transient && !isOffset &&
            match optStr ref "suffix" with
            | none => !isSlot && ["uint256", "int256", "bytes32"].any (ty == some ·)
            | some "slot" => isSlot && !isState && optStr decl "storageLocation" == some "storage"
            | some _ => false

/-- A block that neither touches transient storage nor exchanges narrow stack words with
Solidity, so it composes with the transient-state lowering. -/
private def transientNeutralAssembly (decls stateVars : RBMap Nat Json compare)
    (asm : Json) : Bool :=
  !yulCallsTransientSensitive ((field? asm "AST").getD .null) &&
    match field? asm "externalReferences" with
    | some (.arr refs) => refs.all (transientNeutralReference decls stateVars)
    | none => true
    | some _ => false

/-! ### Structured blocks admitted in transient closures

Two further block families compose with the transient-state lowering although they call a
transient-sensitive builtin. Both are matched by Yul AST structure and the declared types of
the referenced locals, never by library, function or variable names.

* Structured low-level calls: `ok := staticcall(gas(), target, add(data, 0x20), mload(data), 0, 0)`,
  `ok := call(gas(), target, value, add(data, 0x20), mload(data), 0, 0)` (with `value` either
  literal `0` or a `uint256` local), `n := returndatasize()`, the `LowLevelCall.returnData()`
  free-memory allocation copy (`matchYulReturndataCopyBlock?`) into a `bytes memory` local, and
  the return-data bubble (either the 0-arg free-pointer form
  `let p := mload(0x40) returndatacopy(p, 0, returndatasize()) revert(p, returndatasize())` or
  the 1-arg `revert(add(d, 0x20), mload(d))` over a `bytes memory` local).
  The result is a `bool` the builtin bounds to 0/1, a full-word `uint256`, or a freshly allocated
  `bytes memory` buffer; the target is an address-typed local, which the EVM truncates to 160
  bits whatever its high bits, and `value` is a full-word `uint256`, so legacy and via-IR agree.
  The callee runs in the transaction's transient frame, which the model keeps across callbacks
  (`beginReentrantFrame`), so a callback reads and writes the same transient values as on the EVM.
* Hashed-base transient words: a single `tstore(S, v)` or `v := tload(S)` whose slot `S` is a
  compile-time `bytes32` base `B ≥ 2^128` (a constant, or a local initialized from one and never
  reassigned), `add(B, k)` with a literal `k` and `B + k < 2^256`, `add(B, i)` with a full-word
  (`uint256` or `bytes32`) local `i`, or `add(B, and(i, M))` with a full-word local `i`, a literal
  mask `M < 2^128` and `B + M < 2^256`. Because `B`, `i` and `v` are full 256-bit words (no narrow
  sub-word high bits where legacy and via-IR diverge) and transient state variables share the same
  `transientStorage` map with normalized `bool` loads, legacy, via-IR, Denote and compiled Yul
  agree bit-for-bit even if `B + i` wraps modulo `2^256`. A narrow index local stays out because
  it can carry high bits legacy does not clean. -/

private def yulLitNat? (e : Json) : Option Nat :=
  if optStr e "nodeType" == some "YulLiteral" && optStr e "kind" == some "number" then
    (optStr e "value").bind fun raw => Compiler.Hex.parseHexNat? raw <|> raw.toNat?
  else none

private def yulCallArgs? (e : Json) (fname : String) : Option (Array Json) :=
  if optStr e "nodeType" == some "YulFunctionCall" &&
      (field? e "functionName").bind (optStr · "name") == some fname then
    match field? e "arguments" with
    | some (.arr args) => some args
    | _ => none
  else none

private def yulExprCallArgs? (st : Json) (fname : String) : Option (Array Json) :=
  if optStr st "nodeType" == some "YulExpressionStatement" then
    (field? st "expression").bind (yulCallArgs? · fname)
  else none

private def yulIdentName? (e : Json) : Option String :=
  if optStr e "nodeType" == some "YulIdentifier" then optStr e "name" else none

private def isYulZeroArgCall (e : Json) (fname : String) : Bool :=
  yulCallArgs? e fname == some #[]

/-- Byte-level definite initialization, shared by scratch and terminal-window writes.
Callers must bound the range before constructing this mask. -/
def markYulWrittenBytes (written off size : Nat) : Nat :=
  Nat.lor written (Nat.shiftLeft (2 ^ size - 1) off)

/-- Recognize a literal destination and *exactly* `(0, calldatasize())` on the source side. -/
def wholeCopyDestination? (st : Json) : Option Nat := do
  let #[dst, src, len] ← yulExprCallArgs? st "calldatacopy" | none
  guard (yulLitNat? src == some 0 && isYulZeroArgCall len "calldatasize")
  yulLitNat? dst

/-- A raw delegate consumer must use the exact copied interval, have no output window, and
end both branches of the frame with the child's physical returndata. Return the target AST;
its scalar binding is still resolved by normal Yul lowering, never by its spelling. -/
def wholeCopyDelegate? (stmts : Array Json) : Option (Nat × Json) := do
  let #[copy, bind, copyBack, branch] := stmts | none
  let dst ← wholeCopyDestination? copy
  guard (optStr bind "nodeType" == some "YulVariableDeclaration")
  let #[v] ← (field? bind "variables").bind (·.getArr?.toOption) | none
  let name ← optStr v "name"
  let #[gasArg, target, off, len, outOff, outLen] ←
    (field? bind "value").bind (yulCallArgs? · "delegatecall") | none
  guard (isYulZeroArgCall gasArg "gas" && yulLitNat? off == some dst &&
    isYulZeroArgCall len "calldatasize" && yulLitNat? outOff == some 0 && yulLitNat? outLen == some 0)
  let #[d, s, n] ← yulExprCallArgs? copyBack "returndatacopy" | none
  guard (yulLitNat? d == some 0 && yulLitNat? s == some 0 && isYulZeroArgCall n "returndatasize")
  guard (optStr branch "nodeType" == some "YulSwitch" &&
    (field? branch "expression").bind yulIdentName? == some name)
  let #[zero, other] ← (field? branch "cases").bind (·.getArr?.toOption) | none
  guard ((field? zero "value").bind yulLitNat? == some 0 && optStr other "value" == some "default")
  for (arm, op) in [(zero, "revert"), (other, "return")] do
    let #[st] ← ((field? arm "body").bind (field? · "statements")).bind (·.getArr?.toOption) | none
    let #[o, l] ← yulExprCallArgs? st op | none
    guard (yulLitNat? o == some 0 && isYulZeroArgCall l "returndatasize")
  return (dst, target)

private def yulCdsOffset? (e : Json) : Option Nat :=
  if isYulZeroArgCall e "calldatasize" then some 0
  else match yulCallArgs? e "add" with
    | some #[a, b] =>
        if isYulZeroArgCall a "calldatasize" then yulLitNat? b
        else if isYulZeroArgCall b "calldatasize" then yulLitNat? a
        else none
    | _ => none

private def yulAddWithCds? (e : Json) : Option Json := do
  let #[a, b] ← yulCallArgs? e "add" | none
  if isYulZeroArgCall a "calldatasize" then return b
  guard (isYulZeroArgCall b "calldatasize")
  return a

private def isSimpleYulScalar? (e : Json) : Bool :=
  (yulIdentName? e).isSome || (yulLitNat? e).isSome

private def metadataStoreValue? (st : Json) (dst k : Nat) : Option Json := do
  let #[d, v] ← yulExprCallArgs? st "mstore" | none
  guard (yulCdsOffset? d == some (dst + 32 * k))
  guard (isSimpleYulScalar? v)
  return v

private def collectMetadataStores (rest : Array Json) (dst : Nat) (fuel i : Nat)
    (acc : Array Json) : Nat × Array Json :=
  match fuel with
  | 0 => (i, acc)
  | fuel' + 1 =>
      if h : i < rest.size then
        match metadataStoreValue? rest[i] dst acc.size with
        | some v => collectMetadataStores rest dst fuel' (i + 1) (acc.push v)
        | none => (i, acc)
      else (i, acc)

private def yulResultCall? (st : Json) : Option (String × Json) := do
  if optStr st "nodeType" == some "YulAssignment" then
    let #[v] ← (field? st "variableNames").bind (·.getArr?.toOption) | none
    let name ← yulIdentName? v
    let rhs ← field? st "value"
    return (name, rhs)
  guard (optStr st "nodeType" == some "YulVariableDeclaration")
  -- A declared variable is a `YulTypedName`, not a `YulIdentifier`.
  let #[v] ← (field? st "variables").bind (·.getArr?.toOption) | none
  let name ← optStr v "name"
  let rhs ← field? st "value"
  return (name, rhs)

private def fullResultExit? (branch : Json) (name : String) : Option Unit := do
  guard (optStr branch "nodeType" == some "YulSwitch" &&
    (field? branch "expression").bind yulIdentName? == some name)
  let #[zero, other] ← (field? branch "cases").bind (·.getArr?.toOption) | none
  guard ((field? zero "value").bind yulLitNat? == some 0 && optStr other "value" == some "default")
  let arm := fun c => ((field? c "body").bind (field? · "statements")).bind (·.getArr?.toOption)
  let #[bad] ← arm zero | none
  let #[good] ← arm other | none
  let #[b, l] ← yulExprCallArgs? bad "revert" | none
  let #[g, r] ← yulExprCallArgs? good "return" | none
  guard (yulLitNat? b == some 0 && isYulZeroArgCall l "returndatasize" &&
    yulLitNat? g == some 0 && isYulZeroArgCall r "returndatasize")

/-- The bound `b` of a source guard `if gt(name, b) { revert(0, 0) }` with a literal `b`. -/
private def yulRevertAboveBound? (st : Json) (name : String) : Option Nat := do
  guard (optStr st "nodeType" == some "YulIf")
  let #[len, bound] ← (field? st "condition").bind (yulCallArgs? · "gt") | none
  guard (yulIdentName? len == some name)
  let #[exit] ← ((field? st "body").bind (field? · "statements")).bind
    (·.getArr?.toOption) | none
  let #[off, size] ← yulExprCallArgs? exit "revert" | none
  guard (yulLitNat? off == some 0 && yulLitNat? size == some 0)
  yulLitNat? bound

/-- Is the forwarded suffix length at most `cap` on every path into the copy? Either the length
is a literal, or `previous?`, the statement right before the copy, is a source guard with a
bound of at most `cap`. Nothing between that guard and the delegatecall assigns a variable. -/
private def metadataLengthBounded (previous? : Option Json) (lenNode : Json) (cap : Nat) :
    Bool :=
  match yulLitNat? lenNode with
  | some n => decide (n ≤ cap)
  | none =>
      match previous?, yulIdentName? lenNode with
      | some previous, some name => (yulRevertAboveBound? previous name).any (· ≤ cap)
      | _, _ => false

/-- A block matched by `metadataForwardBlock?`. -/
structure MetadataForward where
  /-- Number of statements before the copy; they lower normally. -/
  prefixLength : Nat
  /-- Literal memory destination of the calldata copy. -/
  dst : Nat
  /-- The appended words, in memory order. -/
  metadata : Array Json
  /-- The forwarded length beyond `calldatasize()`. -/
  lengthNode : Json
  /-- The delegatecall target. -/
  targetNode : Json
  /-- Whether the source bounds the length by the `32 * metadata.size` initialized bytes. A
  caller must reject the block otherwise: it would forward memory this shape does not track. -/
  lengthBounded : Bool

/-- Match a whole assembly block that copies all calldata to a literal destination, appends
consecutive 32-byte metadata stores at `destination + calldatasize() + 32*k`, then terminals a
`delegatecall` of `calldatasize() + length` bytes over that footprint and forwards the child's
exact returndata or revert. The match itself does not bound `length`; `lengthBounded` does. -/
def metadataForwardBlock? (stmts : Array Json) : Option MetadataForward := do
  let mut found? : Option (Nat × Nat) := none
  for i in [:stmts.size] do
    if found?.isNone then
      if let some dst := wholeCopyDestination? stmts[i]! then
        found? := some (i, dst)
  let (copyIdx, dst) ← found?
  let rest := stmts.extract (copyIdx + 1) stmts.size
  let (m, metas) := collectMetadataStores rest dst (rest.size + 1) 0 #[]
  guard (m > 0)
  let tail := rest.extract m rest.size
  let #[delStmt, copyBack, exit] := tail | none
  let (resultVar, call) ← yulResultCall? delStmt
  let #[gasArg, target, off, size, outOff, outLen] ← yulCallArgs? call "delegatecall" | none
  guard (isYulZeroArgCall gasArg "gas" && yulLitNat? off == some dst &&
    yulLitNat? outOff == some 0 && yulLitNat? outLen == some 0)
  guard (isSimpleYulScalar? target)
  let lenNode ← yulAddWithCds? size
  guard (isSimpleYulScalar? lenNode)
  let #[d, s, n] ← yulExprCallArgs? copyBack "returndatacopy" | none
  guard (yulLitNat? d == some 0 && yulLitNat? s == some 0 && isYulZeroArgCall n "returndatasize")
  fullResultExit? exit resultVar
  let previous? := if copyIdx = 0 then none else stmts[copyIdx - 1]?
  return { prefixLength := copyIdx, dst, metadata := metas, lengthNode := lenNode,
           targetNode := target,
           lengthBounded := metadataLengthBounded previous? lenNode (32 * metas.size) }

private def yulLetValue? (st : Json) : Option (String × Json) := do
  guard (optStr st "nodeType" == some "YulVariableDeclaration")
  let #[v] ← (field? st "variables").bind (·.getArr?.toOption) | none
  return (← optStr v "name", ← field? st "value")

private def storedAt? (st : Json) (off : Nat) : Option Json := do
  let #[d, v] ← yulExprCallArgs? st "mstore" | none
  guard (yulLitNat? d == some off)
  return v

private def paddedSizeMatches (e : Json) (name : String) : Bool := (do
  let #[t, rounded] ← yulCallArgs? e "add" | none
  let #[sum, mask] ← yulCallArgs? rounded "and" | none
  let #[n, k] ← yulCallArgs? sum "add" | none
  let #[m] ← yulCallArgs? mask "not" | none
  guard (yulLitNat? t == some 164 && yulIdentName? n == some name &&
    yulLitNat? k == some 31 && yulLitNat? m == some 31)
  pure () : Option Unit).isSome

private def trimmedResultExit? (branch : Json) (name : String) : Option Unit := do
  guard (optStr branch "nodeType" == some "YulSwitch" &&
    (field? branch "expression").bind yulIdentName? == some name)
  let #[zero, other] ← (field? branch "cases").bind (·.getArr?.toOption) | none
  guard ((field? zero "value").bind yulLitNat? == some 0 && optStr other "value" == some "default")
  let arm := fun c => ((field? c "body").bind (field? · "statements")).bind (·.getArr?.toOption)
  let #[bad] ← arm zero | none
  let #[good] ← arm other | none
  let #[b, l] ← yulExprCallArgs? bad "revert" | none
  let #[g, trimmed] ← yulExprCallArgs? good "return" | none
  let #[len, drop] ← yulCallArgs? trimmed "sub" | none
  guard (yulLitNat? b == some 0 && isYulZeroArgCall l "returndatasize" &&
    yulLitNat? g == some 64 && isYulZeroArgCall len "returndatasize" && yulLitNat? drop == some 64)

/-- Match the *entire* buffer, one consumer and terminal epilogue. Return only the
selector, trailer and target operands; lexical Solidity constants are resolved by the caller. -/
def paddedCallBlock? (stmts : Array Json) : Option (Nat × Json × Json) := do
  let #[decl, h0, h1, h2, h3, h4, h5, copy, pad, call, back, exit] := stmts | none
  let (n, init) ← yulLetValue? decl
  let #[cds, trailer] ← yulCallArgs? init "sub" | none
  guard (isYulZeroArgCall cds "calldatasize" && (yulLitNat? trailer == some 64 || (yulIdentName? trailer).isSome))
  let sel ← yulLitNat? (← storedAt? h0 0)
  guard (sel < 2^256 && sel % 2^224 == 0)
  for (st, off, op) in [(h1, 4, "address"), (h2, 36, "caller"), (h3, 68, "callvalue")] do
    guard (isYulZeroArgCall (← storedAt? st off) op)
  guard (yulLitNat? (← storedAt? h4 100) == some 128 && yulIdentName? (← storedAt? h5 132) == some n)
  let #[dst, src, count] ← yulExprCallArgs? copy "calldatacopy" | none
  let #[off, z] ← yulExprCallArgs? pad "mstore" | none
  let #[tail, padN] ← yulCallArgs? off "add" | none
  guard (yulLitNat? dst == some 164 && yulLitNat? src == some 0 && yulIdentName? count == some n &&
    yulLitNat? tail == some 164 && yulIdentName? padN == some n && yulLitNat? z == some 0)
  let (result, rhs) ← yulLetValue? call
  let #[gas, target, value, start, size, o, l] ← yulCallArgs? rhs "call" | none
  guard ((yulIdentName? target).isSome || isYulZeroArgCall target "caller")
  guard (result != n && yulIdentName? target != some n && isYulZeroArgCall gas "gas" &&
    isYulZeroArgCall value "callvalue" && paddedSizeMatches size n &&
    [start, o, l].all (fun e => yulLitNat? e == some 0))
  let #[d, s, k] ← yulExprCallArgs? back "returndatacopy" | none
  guard (yulLitNat? d == some 0 && yulLitNat? s == some 0 && isYulZeroArgCall k "returndatasize")
  trimmedResultExit? exit result
  return (sel, trailer, target)

private def terminalScalar? (n : Json) : Option Expr := do
  if let some k := yulLitNat? n then return .literal k
  if isYulZeroArgCall n "caller" then return .caller
  if isYulZeroArgCall n "address" then return .contractAddress
  if isYulZeroArgCall n "callvalue" then return .msgValue
  none

private def terminalWindowWrite? (st : Json) : Option (Nat × Nat × Stmt) := do
  if let some #[d, v] := yulExprCallArgs? st "mstore" then
    let dst ← yulLitNat? d
    return (dst, 32, .mstore (.literal dst) (← terminalScalar? v))
  let #[d, src, n] ← yulExprCallArgs? st "calldatacopy" | none
  guard (isYulZeroArgCall src "calldatasize")
  let dst ← yulLitNat? d
  let len ← yulLitNat? n
  return (dst, len, .calldatacopy (.literal dst) .calldatasize (.literal len))

/-- A closed block may overwrite reserved memory only if it never returns to Solidity.
All operands are literal or frame scalars: neither memory pointers nor Yul locals can alias
the buffer. A zero-fill reads at EOF; no other partial calldata read is authorized here. -/
def terminalInputWindow? (stmts : Array Json) (resultVar : String) : Option (Array Stmt) := do
  let last ← stmts.back?
  let #[retOff, retSize] ← yulExprCallArgs? last "return" | none
  if let #[copy, _] := stmts then
    let dst ← wholeCopyDestination? copy
    guard (yulLitNat? retOff == some dst && isYulZeroArgCall retSize "calldatasize")
    return #[.ecm Compiler.ECM.RawCalldataCopy.module [.literal dst],
      .ecm Compiler.ECM.SolidityReturnRawMemory.module [.literal dst, .calldatasize]]
  -- The only continuation is RETURN(0,0); dirty scratch or heap bytes cannot escape.
  guard (yulLitNat? retOff == some 0 && yulLitNat? retSize == some 0 && stmts.size ≥ 3)
  let callStmt := stmts[stmts.size - 2]!
  let #[call] ← yulExprCallArgs? callStmt "pop" | none
  let #[gasArg, targetArg, valueArg, baseArg, sizeArg, outArg, outSizeArg] ←
    yulCallArgs? call "call" | none
  guard (isYulZeroArgCall gasArg "gas" && yulLitNat? outArg == some 0 &&
    yulLitNat? outSizeArg == some 0)
  let target ← terminalScalar? targetArg
  let value ← terminalScalar? valueArg
  let base ← yulLitNat? baseArg
  let size ← yulLitNat? sizeArg
  guard (size > 0 && base + size ≤ 0x1000)
  let mut out : Array Stmt := #[]
  let mut written := 0
  for st in stmts.pop.pop do
    let (dst, len, op) ← terminalWindowWrite? st
    guard (base ≤ dst && dst + len ≤ base + size)
    written := markYulWrittenBytes written dst len
    out := out.push op
  guard ((List.range size).all fun i => written.testBit (base + i))
  let input := [Expr.literal base, .literal size, .literal 0, .literal 0]
  let op := if yulLitNat? valueArg == some 0 then
    Stmt.ecm (Compiler.ECM.YulMemoryCall.module false resultVar) (target :: input)
  else .ecm (Compiler.ECM.YulMemoryValueCall.module resultVar) (target :: value :: input)
  return out.push op |>.push (.ecm Compiler.ECM.SolidityReturnRawMemory.module
    [.literal 0, .literal 0])

/-- Single-target `x := rhs`: the target name and the right-hand side. -/
private def yulSingleAssign? (st : Json) : Option (String × Json) := do
  guard (optStr st "nodeType" == some "YulAssignment")
  let #[v] ← (field? st "variableNames").bind (·.getArr?.toOption) | none
  return (← yulIdentName? v, ← field? st "value")

/-- `(add(buf, 0x20), mload(buf))` (either `add` order) for one identifier `buf`. -/
private def yulBytesPayload? (offArg lenArg : Json) : Option String := do
  let #[a, b] ← yulCallArgs? offArg "add" | none
  let buf ← if yulLitNat? b == some 0x20 then yulIdentName? a
    else if yulLitNat? a == some 0x20 then yulIdentName? b else none
  let #[lenBuf] ← yulCallArgs? lenArg "mload" | none
  guard (yulIdentName? lenBuf == some buf)
  return buf

private def declTypeStr (decl : Json) : String :=
  ((field? decl "typeDescriptions").bind (optStr · "typeString")).getD ""

private def isFullWordDecl (decl : Json) : Bool :=
  ["uint256", "int256", "bytes32"].contains (declTypeStr decl)

private def isAddressDecl (decl : Json) : Bool :=
  let ty := declTypeStr decl
  ty == "address" || ty == "address payable" || ty.startsWith "contract "

private def isBytesMemoryDecl (decl : Json) : Bool :=
  optStr decl "storageLocation" == some "memory" &&
    (declTypeStr decl == "bytes" || declTypeStr decl == "bytes memory")

/-- The external references of a block by Yul name, each to a plain (suffix-free,
single-word) declaration: a local of the closure body (`false`) or a constant (`true`).
State variables that are not constants, transient variables, `.slot` and `.offset`
references make it `none`. -/
private def plainExternalRefs? (decls constants : RBMap Nat Json compare) (asm : Json) :
    Option (RBMap String (Json × Bool) compare) := do
  let refs ← match field? asm "externalReferences" with
    | some (.arr refs) => some refs
    | none => some #[]
    | some _ => none
  refs.foldlM (init := RBMap.empty) fun acc ref => do
    guard ((field? ref "isSlot").bind (·.getBool?.toOption) != some true)
    guard ((field? ref "isOffset").bind (·.getBool?.toOption) != some true)
    guard (field? ref "suffix").isNone
    guard ((field? ref "valueSize").bind (·.getNat?.toOption) == some 1)
    let id ← (field? ref "declaration").bind (·.getNat?.toOption)
    let (decl, isConst) ← match decls.find? id, constants.find? id with
      | some d, _ =>
          if (field? d "stateVariable").bind (·.getBool?.toOption) == some true then none
          else some (d, false)
      | none, some c => some (c, true)
      | none, none => none
    guard (optStr decl "mutability" != some "transient")
    let name ← optStr decl "name"
    match acc.find? name with
    | some (prev, _) =>
        guard ((field? prev "id").bind (·.getNat?.toOption) == some id)
        return acc
    | none => return acc.insert name (decl, isConst)

private def refKeysWithin (refs : RBMap String (Json × Bool) compare)
    (allowed : List String) : Bool :=
  refs.fold (fun ok k _ => ok && allowed.contains k) true

private def localRef? (refs : RBMap String (Json × Bool) compare) (name : String) :
    Option Json := do
  let (decl, isConst) ← refs.find? name
  guard !isConst
  return decl

/-- The statements of a block's Yul AST. -/
private def yulStatements? (asm : Json) : Option (Array Json) := do
  let ast ← field? asm "AST"
  guard (optStr ast "nodeType" == some "YulBlock")
  (field? ast "statements").bind (·.getArr?.toOption)

/-- Matches the standard OpenZeppelin v5 `LowLevelCall.returnData()` inline-assembly block
that allocates a `bytes memory` buffer at the free-memory pointer and copies the complete
return data into it:

    result := mload(0x40)
    mstore(result, returndatasize())
    returndatacopy(add(result, 0x20), 0x00, returndatasize())
    mstore(0x40, add(result, add(0x20, returndatasize())))

Also admits an optional leading `let size := returndatasize()` and standard 32-byte-aligned
free-memory pointer updates. Returns `some resName` on match. -/
def matchYulReturndataCopyBlock? (stmts : Array Json) : Option String := do
  let yulLit? (e : Json) : Option Nat :=
    if optStr e "nodeType" == some "YulLiteral" && optStr e "kind" == some "number" then
      (optStr e "value").bind fun raw => Compiler.Hex.parseHexNat? raw <|> raw.toNat?
    else none
  let yulCall? (e : Json) (fname : String) : Option (Array Json) :=
    if optStr e "nodeType" == some "YulFunctionCall" &&
        (field? e "functionName").bind (optStr · "name") == some fname then
      match field? e "arguments" with
      | some (.arr args) => some args
      | _ => none
    else none
  let yulExprCall? (st : Json) (fname : String) : Option (Array Json) :=
    if optStr st "nodeType" == some "YulExpressionStatement" then
      (field? st "expression").bind (yulCall? · fname)
    else none
  let isIdent (e : Json) (name : String) : Bool :=
    optStr e "nodeType" == some "YulIdentifier" && optStr e "name" == some name
  let isRds (e : Json) : Bool :=
    match yulCall? e "returndatasize" with
    | some #[] => true
    | _ => false
  let (szVar?, rest) : Option String × Array Json :=
    if stmts.size == 5 then
      let st0 := stmts[0]!
      if optStr st0 "nodeType" == some "YulVariableDeclaration" then
        match field? st0 "variables", field? st0 "value" with
        | some (.arr #[v]), some val =>
            if optStr v "type" == some "" && isRds val then
              match optStr v "name" with
              | some nm => (some nm, stmts.extract 1 5)
              | none => (none, #[])
            else (none, #[])
        | _, _ => (none, #[])
      else (none, #[])
    else if stmts.size == 4 then
      (none, stmts)
    else (none, #[])
  guard (rest.size == 4)
  let isLen (e : Json) : Bool :=
    isRds e || szVar?.any (isIdent e ·)
  -- 1. `res := mload(0x40)`
  let stAssign := rest[0]!
  guard (optStr stAssign "nodeType" == some "YulAssignment")
  let resName ← match field? stAssign "variableNames", field? stAssign "value" with
    | some (.arr #[v]), some val =>
        if optStr v "nodeType" == some "YulIdentifier" then
          match yulCall? val "mload" with
          | some #[a] => if yulLit? a == some 0x40 then optStr v "name" else none
          | _ => none
        else none
    | _, _ => none
  let isResPlus (e : Json) (off : Nat) : Bool :=
    match yulCall? e "add" with
    | some #[a, b] => (isIdent a resName && yulLit? b == some off) ||
                      (isIdent b resName && yulLit? a == some off)
    | _ => false
  -- 2. `mstore(res, len)`
  let #[mDst, mLen] ← yulExprCall? rest[1]! "mstore" | none
  guard (isIdent mDst resName && isLen mLen)
  -- 3. `returndatacopy(add(res, 0x20), 0, len)`
  let #[cDst, cSrc, cLen] ← yulExprCall? rest[2]! "returndatacopy" | none
  guard (isResPlus cDst 0x20 && yulLit? cSrc == some 0 && isLen cLen)
  -- 4. `mstore(0x40, <fmpUpdate>)`
  let #[fmpSlot, fmpVal] ← yulExprCall? rest[3]! "mstore" | none
  guard (yulLit? fmpSlot == some 0x40)
  let isNot31 (e : Json) : Bool :=
    match yulCall? e "not" with
    | some #[a] => yulLit? a == some 0x1f
    | _ => false
  let isAddLitLen (e : Json) (k : Nat) : Bool :=
    match yulCall? e "add" with
    | some #[a, b] => (isLen a && yulLit? b == some k) || (isLen b && yulLit? a == some k)
    | _ => false
  let isAligned (e : Json) (k : Nat) : Bool :=
    match yulCall? e "and" with
    | some #[a, b] => (isAddLitLen a k && isNot31 b) || (isAddLitLen b k && isNot31 a)
    | _ => false
  let fmpOk : Bool :=
    match yulCall? fmpVal "add" with
    | some #[a, b] =>
        (isIdent a resName && (isAddLitLen b 0x20 || isAligned b 0x3f)) ||
        (isIdent b resName && (isAddLitLen a 0x20 || isAligned a 0x3f)) ||
        (isResPlus a 0x20 && (isLen b || isAligned b 0x1f)) ||
        (isResPlus b 0x20 && (isLen a || isAligned a 0x1f))
    | _ =>
        match yulCall? fmpVal "and" with
        | some #[a, b] =>
            let checkInner (inner : Json) : Bool :=
              match yulCall? inner "add" with
              | some #[x, y] =>
                  (isResPlus x 0x20 && isAddLitLen y 0x1f) ||
                  (isResPlus y 0x20 && isAddLitLen x 0x1f) ||
                  (isIdent x resName && isAddLitLen y 0x3f) ||
                  (isIdent y resName && isAddLitLen x 0x3f)
              | _ => false
            (checkInner a && isNot31 b) || (checkInner b && isNot31 a)
        | _ => false
  guard fmpOk
  return resName

/-- `ok := staticcall(gas(), t, add(d, 0x20), mload(d), 0, 0)` or
`ok := call(gas(), t, v, add(d, 0x20), mload(d), 0, 0)` with `v` either literal `0` or a
`uint256` local, and `ok : bool`, `t` address-typed and `d : bytes memory` locals. -/
private def structuredCallNoReturn (refs : RBMap String (Json × Bool) compare)
    (stmts : Array Json) : Bool := Id.run do
  let #[st] := stmts | return false
  let some (ok, rhs) := yulSingleAssign? st | return false
  let some (args, extraAllowed) :=
      (yulCallArgs? rhs "staticcall").map (·, ([] : List String)) <|>
      (yulCallArgs? rhs "call").bind fun a =>
        if a.size != 7 then none
        else if yulLitNat? a[2]! == some 0 then some (a.eraseIdx! 2, [])
        else match yulIdentName? a[2]! with
          | some v =>
              if (localRef? refs v).any (declTypeStr · == "uint256") then
                some (a.eraseIdx! 2, [v])
              else none
          | none => none
    | return false
  let #[g, target, off, len, outOff, outLen] := args | return false
  let some t := yulIdentName? target | return false
  let some d := yulBytesPayload? off len | return false
  let typed := (localRef? refs ok).any (declTypeStr · == "bool") &&
    (localRef? refs t).any isAddressDecl && (localRef? refs d).any isBytesMemoryDecl
  return isYulZeroArgCall g "gas" && yulLitNat? outOff == some 0 &&
    yulLitNat? outLen == some 0 && typed && refKeysWithin refs ([ok, t, d] ++ extraAllowed)

/-- `n := returndatasize()` into a `uint256` local. -/
private def structuredReturnDataSize (refs : RBMap String (Json × Bool) compare)
    (stmts : Array Json) : Bool := Id.run do
  let #[st] := stmts | return false
  let some (n, rhs) := yulSingleAssign? st | return false
  return isYulZeroArgCall rhs "returndatasize" &&
    (localRef? refs n).any (declTypeStr · == "uint256") && refKeysWithin refs [n]

/-- `LowLevelCall.returnData()` block (`matchYulReturndataCopyBlock?`) allocating into a
`bytes memory` local with no other external references. -/
private def structuredReturnDataCopy (refs : RBMap String (Json × Bool) compare)
    (stmts : Array Json) : Bool :=
  match matchYulReturndataCopyBlock? stmts with
  | some resName =>
      (localRef? refs resName).any isBytesMemoryDecl && refKeysWithin refs [resName]
  | none => false

/-- The return-data bubble: either the 0-arg free-pointer form
`let p := mload(0x40) returndatacopy(p, 0, returndatasize()) revert(p, returndatasize())`
with no external reference, or the 1-arg form `revert(add(d, 0x20), mload(d))` over a
`bytes memory` local `d`. -/
private def structuredBubbleRevert (refs : RBMap String (Json × Bool) compare)
    (stmts : Array Json) : Bool := Id.run do
  if let #[st] := stmts then
    let some #[offArg, lenArg] := yulExprCallArgs? st "revert" | return false
    let some d := yulBytesPayload? offArg lenArg | return false
    return (localRef? refs d).any isBytesMemoryDecl && refKeysWithin refs [d]
  let #[decl, copy, rev] := stmts | return false
  if optStr decl "nodeType" != some "YulVariableDeclaration" then return false
  let some #[v] := (field? decl "variables").bind (·.getArr?.toOption) | return false
  let some p := optStr v "name" | return false
  let some init := field? decl "value" | return false
  let some #[c, s, l] := yulExprCallArgs? copy "returndatacopy" | return false
  let some #[rp, rl] := yulExprCallArgs? rev "revert" | return false
  return (yulCallArgs? init "mload").any (·.map yulLitNat? == #[some 0x40]) &&
    yulIdentName? c == some p && yulLitNat? s == some 0 && isYulZeroArgCall l "returndatasize" &&
    yulIdentName? rp == some p && isYulZeroArgCall rl "returndatasize" && refs.isEmpty

private def hexBytes? (hex : String) : Option ByteArray :=
  if hex.length % 2 != 0 then none else
    (List.range (hex.length / 2)).foldlM (init := ByteArray.empty) fun out i => do
      let byte ← Compiler.Hex.parseHexNat? ("0x" ++ ((hex.drop (2 * i)).take 2).toString)
      return out.push (UInt8.ofNat byte)

private def word32 (n : Nat) : ByteArray :=
  ⟨(List.range 32).toArray.map fun i => UInt8.ofNat (n / 2 ^ (8 * (31 - i)) % 256)⟩

private def exprType (e : Json) : String :=
  ((field? e "typeDescriptions").bind (optStr · "typeString")).getD ""

/-- Whether a value of type `ty` converts to `bytes32` / `uint256` without changing its word. -/
private def wordPreservingType (ty : String) : Bool :=
  ty == "bytes32" || ty == "uint256" || ty.startsWith "int_const " ||
  ((ty.startsWith "uint") && ((ty.drop 4).toString.toNat?).any (· ≤ 256))

private def isConstantDecl (decl : Json) : Bool :=
  (field? decl "constant").bind (·.getBool?.toOption) == some true ||
  optStr decl "mutability" == some "constant"

mutual
/-- Compile-time bytes of a string/hex literal, `bytes(...)` of one, or `abi.encode` of
compile-time words. -/
private def constBytes? (constants : RBMap Nat Json compare) : Nat → Json → Option ByteArray
  | 0, _ => none
  | fuel + 1, e =>
      match optStr e "nodeType" with
      | some "Literal" =>
          if ["string", "unicodeString", "hexString"].contains ((optStr e "kind").getD "") then
            (optStr e "hexValue").bind hexBytes?
          else none
      | some "FunctionCall" =>
          let args := ((field? e "arguments").bind (·.getArr?.toOption)).getD #[]
          if optStr e "kind" == some "typeConversion" && exprType e == "bytes memory" then
            match args with
            | #[arg] => constBytes? constants fuel arg
            | _ => none
          else if optStr e "kind" == some "functionCall" &&
              (field? e "expression").any (fun callee =>
                optStr callee "nodeType" == some "MemberAccess" &&
                optStr callee "memberName" == some "encode" &&
                (field? callee "expression").any fun base =>
                  (field? base "referencedDeclaration").bind (·.getInt?.toOption) == some (-1)) then
            args.foldlM (init := ByteArray.empty) fun acc arg =>
              (constWord? constants fuel arg).map (acc ++ word32 ·)
          else none
      | _ => none

/-- Compile-time 256-bit value of a number literal, a constant, `keccak256` of compile-time
bytes, a word-preserving `bytes32` / `uint256` conversion, or `+`, `-`, `&`, `|`, `^`, `~`
over such values. -/
private def constWord? (constants : RBMap Nat Json compare) : Nat → Json → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
      match optStr e "nodeType" with
      | some "TupleExpression" =>
          match (field? e "components").bind (·.getArr?.toOption) with
          | some #[inner] => constWord? constants fuel inner
          | _ => none
      | some "Literal" =>
          if optStr e "kind" != some "number" || (field? e "subdenomination").any (!·.isNull) then
            none
          else (optStr e "value").bind fun raw =>
            let clean := String.join (raw.splitOn "_")
            (Compiler.Hex.parseHexNat? clean <|> clean.toNat?).filter (· < 2 ^ 256)
      | some "Identifier" =>
          (field? e "referencedDeclaration").bind (·.getNat?.toOption) |>.bind fun id =>
            (constants.find? id).bind fun decl =>
              if isConstantDecl decl && wordPreservingType (declTypeStr decl) then
                (field? decl "value").bind (constWord? constants fuel)
              else none
      | some "FunctionCall" =>
          let args := ((field? e "arguments").bind (·.getArr?.toOption)).getD #[]
          if optStr e "kind" == some "typeConversion" then
            match args with
            | #[arg] =>
                if (exprType e == "bytes32" || exprType e == "uint256") &&
                    wordPreservingType (exprType arg) then constWord? constants fuel arg
                else none
            | _ => none
          else if optStr e "kind" == some "functionCall" &&
              (field? e "expression").any (fun callee =>
                (field? callee "referencedDeclaration").bind (·.getInt?.toOption) == some (-8)) then
            match args with
            | #[arg] => (constBytes? constants fuel arg).map fun bytes =>
                KeccakEngine.byteArrayToNatBE (KeccakEngine.keccak256 bytes)
            | _ => none
          else none
      | some "UnaryOperation" =>
          if optStr e "operator" == some "~" then
            (field? e "subExpression").bind (constWord? constants fuel) |>.map (2 ^ 256 - 1 - ·)
          else none
      | some "BinaryOperation" =>
          match (field? e "leftExpression").bind (constWord? constants fuel),
              (field? e "rightExpression").bind (constWord? constants fuel),
              optStr e "operator" with
          | some l, some r, some "+" => if l + r < 2 ^ 256 then some (l + r) else none
          | some l, some r, some "-" => if r ≤ l then some (l - r) else none
          | some l, some r, some "&" => some (l &&& r)
          | some l, some r, some "|" => some (l ||| r)
          | some l, some r, some "^" => some (l ^^^ r)
          | _, _, _ => none
      | _ => none
end

/-- Initial value of the local declared by `id` in a single-declaration statement. -/
private partial def localInitializer? (id : Nat) : Json → Option Json
  | j@(.obj fields) =>
      let here := do
        guard (optStr j "nodeType" == some "VariableDeclarationStatement")
        let #[decl] ← (field? j "declarations").bind (·.getArr?.toOption) | none
        guard ((field? decl "id").bind (·.getNat?.toOption) == some id)
        let init ← field? j "initialValue"
        guard !init.isNull
        return init
      here <|> fields.foldl (fun found _ v => found <|> localInitializer? id v) none
  | .arr xs => xs.findSome? (localInitializer? id)
  | _ => none

private partial def mentionsDecl (id : Nat) : Json → Bool
  | j@(.obj fields) =>
      (field? j "referencedDeclaration").bind (·.getNat?.toOption) == some id ||
        fields.foldl (fun found _ v => found || mentionsDecl id v) false
  | .arr xs => xs.any (mentionsDecl id)
  | _ => false

private partial def yulAssignsName (name : String) : Json → Bool
  | j@(.obj fields) =>
      (optStr j "nodeType" == some "YulAssignment" &&
        ((field? j "variableNames").bind (·.getArr?.toOption)).any
          (·.any (yulIdentName? · == some name))) ||
        fields.foldl (fun found _ v => found || yulAssignsName name v) false
  | .arr xs => xs.any (yulAssignsName name)
  | _ => false

/-- Whether the local `id` (Yul name `name`) is written anywhere below `j` after its
declaration: a Solidity assignment, `++` / `--` / `delete`, or a Yul assignment in a block that
references it. -/
private partial def localWritten (id : Nat) (name : String) : Json → Bool
  | j@(.obj fields) =>
      let here := match optStr j "nodeType" with
        | some "Assignment" => mentionsDecl id ((field? j "leftHandSide").getD .null)
        | some "UnaryOperation" =>
            ["++", "--", "delete"].contains ((optStr j "operator").getD "") &&
              mentionsDecl id ((field? j "subExpression").getD .null)
        | some "InlineAssembly" =>
            ((field? j "externalReferences").bind (·.getArr?.toOption)).any (·.any fun ref =>
              (field? ref "declaration").bind (·.getNat?.toOption) == some id) &&
              yulAssignsName name ((field? j "AST").getD .null)
        | _ => false
      here || fields.foldl (fun found _ v => found || localWritten id name v) false
  | .arr xs => xs.any (localWritten id name)
  | _ => false

/-- Least base admitted for a hashed transient slot: above every linear transient slot. -/
private def hashedTransientBase : Nat := 2 ^ 128

/-- The compile-time value `B ≥ 2^128` of the `bytes32` base named by `node`: a constant, or a
local of `fn` initialized from a compile-time value and never written again. -/
private def hashedBase? (constants : RBMap Nat Json compare) (fn : Json)
    (refs : RBMap String (Json × Bool) compare) (node : Json) : Option Nat := do
  let name ← yulIdentName? node
  let (decl, isConst) ← refs.find? name
  guard (declTypeStr decl == "bytes32")
  let init ← if isConst then field? decl "value" else do
    let id ← (field? decl "id").bind (·.getNat?.toOption)
    let body ← field? fn "body"
    guard !(localWritten id name body)
    localInitializer? id body
  let base ← constWord? constants 32 init
  guard (hashedTransientBase ≤ base && base < 2 ^ 256)
  return base

/-- The names a hashed transient slot operand uses, when it is `B`, `add(B, k)`, `add(B, i)`
for a full-word (`uint256`/`bytes32`) local `i`, or `add(B, and(i, M))` (either argument order). -/
private def hashedSlotNames? (constants : RBMap Nat Json compare) (fn : Json)
    (refs : RBMap String (Json × Bool) compare) (slot : Json) : Option (List String) :=
  let baseName := fun node => do
    let _ ← hashedBase? constants fn refs node
    yulIdentName? node
  (baseName slot).map ([·]) <|> do
    let #[a, b] ← yulCallArgs? slot "add" | none
    let offset := fun (baseNode off : Json) => do
      let base ← hashedBase? constants fn refs baseNode
      let bName ← yulIdentName? baseNode
      if let some k := yulLitNat? off then
        guard (base + k < 2 ^ 256)
        return [bName]
      if let some i := yulIdentName? off then
        guard ((localRef? refs i).any fun d =>
          declTypeStr d == "uint256" || declTypeStr d == "bytes32")
        return [bName, i]
      let #[x, y] ← yulCallArgs? off "and" | none
      let (i, m) ← match yulIdentName? x, yulLitNat? y, yulIdentName? y, yulLitNat? x with
        | some i, some m, _, _ => some (i, m)
        | _, _, some i, some m => some (i, m)
        | _, _, _, _ => none
      guard (m < hashedTransientBase && base + m < 2 ^ 256)
      guard ((localRef? refs i).any fun d =>
        declTypeStr d == "uint256" || declTypeStr d == "bytes32")
      return [bName, i]
    offset a b <|> offset b a

/-- A single `tstore(S, v)` with `v` a full-word local or a literal, or `v := tload(S)` into a
full-word local, at a hashed transient slot `S`. -/
private def hashedTransientWord (constants : RBMap Nat Json compare) (fn : Json)
    (refs : RBMap String (Json × Bool) compare) (stmts : Array Json) : Bool := Id.run do
  let #[st] := stmts | return false
  if let some #[slot, value] := yulExprCallArgs? st "tstore" then
    let some used := hashedSlotNames? constants fn refs slot | return false
    if (yulLitNat? value).any (· < 2 ^ 256) then return refKeysWithin refs used
    let some v := yulIdentName? value | return false
    return (localRef? refs v).any isFullWordDecl && refKeysWithin refs (v :: used)
  let some (out, rhs) := yulSingleAssign? st | return false
  let some #[slot] := yulCallArgs? rhs "tload" | return false
  let some used := hashedSlotNames? constants fn refs slot | return false
  return (localRef? refs out).any isFullWordDecl && refKeysWithin refs (out :: used)

/-- Return the parameter `declId` when `stmts` is a single-statement parameterized
`tload(slot)` or `tstore(slot, val)` wrapper (such as OpenZeppelin `TransientSlot.tload` /
`tstore` over a `bytes32`/UDVT slot parameter of `fn`), whose disjointness from linear
transient state variables (`slot >= 2^128`) is verified at lowering time once the inlined
`slot` expression is known. -/
private def parameterizedTransientSlotParamId? (fn : Json)
    (refs : RBMap String (Json × Bool) compare) (stmts : Array Json) : Option Nat := do
  let isWordOrBool := fun (d : Json) => isFullWordDecl d || declTypeStr d == "bool"
  let isParamDecl := fun (d : Json) =>
    let id := (field? d "id").bind (·.getNat?.toOption)
    let params := ((field? fn "parameters").bind (field? · "parameters")).bind
      (·.getArr?.toOption) |>.getD #[]
    params.any fun p => (field? p "id").bind (·.getNat?.toOption) == id
  let #[st] := stmts | none
  if let some #[slot, value] := yulExprCallArgs? st "tstore" then
    let sName ← yulIdentName? slot
    let sDecl ← localRef? refs sName
    guard (isParamDecl sDecl)
    let sId ← (field? sDecl "id").bind (·.getNat?.toOption)
    if (yulLitNat? value).any (· < 2 ^ 256) then
      guard (refKeysWithin refs [sName])
      return sId
    let v ← yulIdentName? value
    guard ((localRef? refs v).any isWordOrBool && refKeysWithin refs [sName, v])
    return sId
  let (out, rhs) ← yulSingleAssign? st
  let #[slot] ← yulCallArgs? rhs "tload" | none
  let sName ← yulIdentName? slot
  let sDecl ← localRef? refs sName
  guard (isParamDecl sDecl)
  let sId ← (field? sDecl "id").bind (·.getNat?.toOption)
  guard ((localRef? refs out).any isWordOrBool && refKeysWithin refs [out, sName])
  return sId

/-- A structured low-level call or hashed-base transient word block (see above). -/
private def structuredTransientAssembly (decls constants : RBMap Nat Json compare)
    (fn asm : Json) : Bool := Id.run do
  let some stmts := yulStatements? asm | return false
  let some refs := plainExternalRefs? decls constants asm | return false
  return structuredCallNoReturn refs stmts || structuredReturnDataSize refs stmts ||
    structuredReturnDataCopy refs stmts || structuredBubbleRevert refs stmts ||
    hashedTransientWord constants fn refs stmts

def noteFn (fn : Json) : M Unit := do
  rejectForwardedAssembly fn
  let decls := variableDeclarations RBMap.empty fn
  let stateVars := (← get).stateVars
  let constants := (← get).numericConstants
  let blocks := inlineAssemblyBlocks ((field? fn "body").getD .null)
  for asm in blocks do
    unless transientNeutralAssembly decls stateVars asm ||
        structuredTransientAssembly decls constants fn asm do
      let paramId? := do
        let stmts ← yulStatements? asm
        let refs ← plainExternalRefs? decls constants asm
        parameterizedTransientSlotParamId? fn refs stmts
      if let some sId := paramId? then
        modify fun e =>
          if e.paramTransientSlotDecls.contains sId then e
          else { e with paramTransientSlotDecls := e.paramTransientSlotDecls.push sId }
      else if (← get).rootAssembly.isNone then
        modify fun e => { e with rootAssembly := some asm }
  let id ← mNat (← mField fn "id")
  let env ← get
  unless env.included.any (·.declId == id) do
    let name ← mStr (← mField fn "name")
    let mut tys : Array String := #[]
    if (← mKind fn) == "VariableDeclaration" then
      let (paramSpecs, _) ← publicVarGetterParamTypes (← mField fn "typeName")
      tys := paramSpecs.map Prod.fst
    else
      let params ← mArr (← mField (← mField fn "parameters") "parameters")
      for p in params do
        tys := tys.push (← liftM (typeString p))
    let contract := env.funContract.find? id |>.getD "<free>"
    modify fun e =>
      let added := e.included.push ⟨contract, name, id, tys⟩
      { e with included := added }

/-- `if cond then [yes] else [no]` with single-statement branches. -/
def iteStmt (cond : Expr) (yes no : Stmt) : Stmt :=
  .ite cond [yes] [no]

def overflowPanic : Stmt := .panic .arithmeticOverflow

def divPanic : Stmt := .panic .divisionByZero

def maxSafeExponent (base bits : Nat) : Nat := Id.run do
  let limit := 2 ^ bits
  let mut acc := 1
  let mut exp := 0
  for _ in [:bits] do
    if acc * base < limit then
      acc := acc * base
      exp := exp + 1
  return exp

def maxSafeBase (exponent bits : Nat) : Nat := Id.run do
  if exponent >= bits then
    return 1
  let limit := 2 ^ bits
  let boundBits := bits / exponent + 1
  let mut lo := 0
  let mut hi := 2 ^ boundBits
  for _ in [:boundBits + 2] do
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      if mid ^ exponent < limit then
        lo := mid
      else
        hi := mid - 1
  return lo

def isFullWordYulScalar : ParamType → Bool
  | .uint256 | .int256 | .bytes32 => true
  | _ => false

partial def isProvablyBoundedYulExpr (scalarType : ParamType) (expr : Expr) : Bool :=
  let bits? : Option Nat := match scalarType with
    | .bool => some 1
    | .uint8 => some 8
    | .uint16 => some 16
    | .uintN bits => some bits
    | .address => some 160
    | _ => none
  match bits? with
  | none => false
  | some bits =>
      match expr with
      | .byte _ _ => bits ≥ 8
      | .lt _ _ | .gt _ _ | .slt _ _ | .sgt _ _ | .eq _ _ | .logicalNot _ => bits ≥ 1
      | .bitAnd (.literal mask) _ | .bitAnd _ (.literal mask) => mask < 2 ^ bits
      | .bitAnd lhs rhs => isProvablyBoundedYulExpr scalarType lhs || isProvablyBoundedYulExpr scalarType rhs
      | .shr (.literal shift) _ => shift ≥ 256 - bits
      | .mod _ (.literal m) => 0 < m && m ≤ 2 ^ bits
      | _ => false

/-! ## Layer I: Universal Expression & Type Helper MetaSpec -/

/-- **Layer I MetaSpec** for `ExprHelpers`:
1. Every sibling-order-independent expression is also an atom (`isOrderIndependentSibling e = true → isAtom e = true`).
2. `localParamType` extends `paramType` conservatively (`paramType ty = some p → localParamType ty = some p`).
3. Full-word Yul scalars (`isFullWordYulScalar p = true`) are exactly `.uint256`, `.int256`, or `.bytes32`. -/
structure ExprHelperMetaSpec (e : Expr) (ty : String) (p : ParamType) : Prop where
  sibling_implies_atom :
    isOrderIndependentSibling e = true → isAtom e = true
  localParamType_extends_paramType :
    ∀ q, paramType ty = some q → localParamType ty = some q
  fullWord_iff :
    isFullWordYulScalar p = true ↔ (p = .uint256 ∨ p = .int256 ∨ p = .bytes32)

/-- Universal theorem establishing `ExprHelperMetaSpec` for all `(e, ty, p)`. -/
theorem exprHelper_satisfies_metaSpec (e : Expr) (ty : String) (p : ParamType) :
    ExprHelperMetaSpec e ty p where
  sibling_implies_atom hSib := by
    cases e <;> simp_all [isOrderIndependentSibling, isAtom]
  localParamType_extends_paramType q hParam := by
    simp [localParamType, hParam]
  fullWord_iff := by
    cases p <;> simp [isFullWordYulScalar]

/-! ## Layer II: 1–3 Line Projection Corollaries -/

theorem orderIndependentSibling_isAtom (e : Expr)
    (h : isOrderIndependentSibling e = true) : isAtom e = true :=
  (exprHelper_satisfies_metaSpec e "" .uint256).sibling_implies_atom h

theorem localParamType_of_paramType (ty : String) (q : ParamType)
    (h : paramType ty = some q) : localParamType ty = some q :=
  (exprHelper_satisfies_metaSpec (.literal 0) ty q).localParamType_extends_paramType q h

theorem isFullWordYulScalar_iff (p : ParamType) :
    isFullWordYulScalar p = true ↔ (p = .uint256 ∨ p = .int256 ∨ p = .bytes32) :=
  (exprHelper_satisfies_metaSpec (.literal 0) "" p).fullWord_iff

theorem uint8_not_fullWordYulScalar : isFullWordYulScalar .uint8 = false := by
  decide

/-- Only `address` words are cleaned; a full-word Yul scalar never is. -/
theorem cleanYulNarrowWord?_eq_none_of_fullWord (p : ParamType) (word : Expr)
    (h : isFullWordYulScalar p = true) : cleanYulNarrowWord? p word = none := by
  cases p <;> first | rfl | simp [isFullWordYulScalar] at h

theorem address_not_fullWordYulScalar : isFullWordYulScalar .address = false := by
  decide

/-! ## Layer III: Concrete `by decide` Witnesses -/

theorem witness_isAtom_caller :
    isAtom .caller = true := by decide

theorem witness_isAtom_add_false :
    isAtom (.add (.literal 1) (.literal 2)) = false := by decide

theorem witness_isOrderIndependentSibling_localVar_false :
    isOrderIndependentSibling (.localVar "x") = false := by decide

theorem witness_isStorageKeyCaptureExpr_storage :
    isStorageKeyCaptureExpr (.storage "slot0") = true := by decide

theorem witness_isSafeMemberWriteKeyPrelude_checkedSub :
    isSafeMemberWriteKeyPrelude #[
      .letVar "_k" (.literal 0),
      .ite (.lt (.localVar "n") (.literal 1))
        [.panic .arithmeticOverflow]
        [.assignVar "_k" (.sub (.localVar "n") (.literal 1))]
    ] = true := by decide

theorem witness_isSafeMemberWriteKeyPrelude_undeclaredAssign_false :
    isSafeMemberWriteKeyPrelude #[
      .assignVar "n" (.add (.localVar "n") (.literal 1))
    ] = false := by decide

theorem witness_isFullWordYulScalar_uint256 :
    isFullWordYulScalar .uint256 = true := by decide

end Compiler.CompilationModel.SolidityImport
