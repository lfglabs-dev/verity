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
  /-- Exit flag of the innermost Yul `for` loop body that may `break`: `0` keeps the loop
      running, nonzero means the loop has left (a `break`, or a condition that turned false).
      Tracked apart from `loopExit` because a Yul loop can sit inside an inlined helper loop,
      whose own flag a Yul `break` must never touch. -/
  yulBreakFlag : Option String := none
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

abbrev Env.byRefFlatStructs (e : Env) : List Nat :=
  e.cursorState.byRefFlatStructs

abbrev Env.mutableByRefFlatStructs (e : Env) : List Nat :=
  e.cursorState.mutableByRefFlatStructs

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
    | _ => false

def convertStructCalldataToMemory (descriptor : MemParam) (at_ : Json) :
    M (Array Stmt × MemParam) := do
  if let some schema := descriptor.schema then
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
`scalarArrayElement?`. -/
def nestedMemArrayType? (ty : String) : Option (String × ParamType × SolidityAbi.ScalarKind) := do
  -- solc spells the memory type `T[] memory[] memory`.
  let ty := ty.replace " memory" ""
  unless ty.endsWith "[][]" do none
  scalarArrayElement? (ty.dropEnd 2).toString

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

theorem witness_isFullWordYulScalar_uint256 :
    isFullWordYulScalar .uint256 = true := by decide

end Compiler.CompilationModel.SolidityImport
