import Compiler.CompilationModel
import Compiler.SolidityImport.SolidityAbi
import Compiler.SolidityImport.AbiSchema

set_option autoImplicit false

/-!
# Core Lowering Types & Descriptor Records (`Compiler.SolidityImport.TypesAndRecords`)

Construct-generic core data structures used across the Solidity importer (`Import.lean`):
* Lowered expression bundles (`Val`, `EncodedBytes`) and storage access paths (`SPath`)
* Storage struct layout descriptors (`StructFixedArrayInfo`, `StructMappingInfo`,
  `StructDynamicArrayInfo`, `RawStructSubStructInfo`, `RawStructMemberInfo`, `RawStructInfo`)
* Local and reference descriptors (`FlatStructLocal`, `Ref`, `AbiElementLocal`,
  `CalldataBytesParam`, `ScalarArrayParam`, `MemParam`, `FnPtr`, `CallArg`)
* Contract-level metadata records (`FieldInfo`, `FnRec`, `ProjRec`, `OpaqRec`, `SrcParam`)
* ABI decode schema/value descriptors (`AbiDecodeTypeItem`, `AbiDecodedValue`)
-/

namespace Compiler.CompilationModel.SolidityImport

open Compiler.CompilationModel

/-- A lowered expression and the statements that must run before it. -/
structure Val where
  pre : Array Stmt
  expr : Expr

structure EncodedBytes where
  hasHeader : Bool := false
  pre : Array Stmt
  pointer : Expr
  size : Expr
  /-- True when allocated by `lowerShortStringAllocAssembly?` (32-byte word reservation with an
  unvalidated user-written length word). -/
  shortStringAlloc : Bool := false
  /-- True when the lowered expression itself allocates a fresh, unaliased `bytes memory` buffer
  (such as a linked library call return). Cleared when read through an identifier. -/
  ownedFresh : Bool := false
  /-- True on a `byteBuffers` entry whose declaration is never reassigned and owns a fresh
  `bytes memory` buffer (a root `bytes memory` parameter, a linked library `bytes memory`
  parameter copy, or a local initialized from an `ownedFresh` buffer), admitting `b[i] = x`
  and `delete b[i]`. -/
  ownedMutable : Bool := false
  /-- When the buffer copies calldata reached through a signed tail check
  (`CalldataBytesParam.signedTail`) without converting it: the condition via-IR's
  conversion to memory checks, over bindings of `pre`. A `bytes`/`string memory`
  helper parameter bound to the buffer emits it at the binding (solc converts
  arguments after evaluating them all); binding it elsewhere rejects under via-IR. -/
  conversionCheck : Option Expr := none
  /-- True when the buffer's bytes begin with a `type(C).creationCode` prefix (alone or
  as the leading component of `bytes.concat` / `abi.encodePacked`) and its declaration
  has never been reassigned. -/
  hasCreationCodePrefix : Bool := false
  /-- True when this buffer may point at a sub-slice repointed in inline assembly. -/
  repointed : Bool := false

inductive SPath where
  | zero (field : String)
  | one (field : String) (key : Expr)
  | two (field : String) (k1 k2 : Expr)
  | outer (field : String) (k1 : Expr)
  | rawSlot (structId : Nat) (slot : Expr)
  | bytesSlot (target : String × Expr) (isString : Bool)

/-- A reassigned `storage` pointer local (`Env.mutableStoragePtrs`). Its path
shape and storage root are fixed at declaration; the mapping key(s) or raw slot
live in writable `letVar` bindings that each reassignment updates in place, so
every later read, write and helper call reads the current binding value. -/
inductive MutableStoragePtr where
  | one (field : String) (key : String)
  | two (field : String) (key1 key2 : String)
  | outer (field : String) (key : String)
  | rawSlot (structId : Nat) (slot : String)

structure StructFixedArrayInfo where
  member : String
  solcType : String
  wordOffset : Nat
  byteOffset : Nat
  length : Nat
  elementWidth : Nat
  arrayType : String
  /-- The element type of a raw-slot struct's fixed array member (`uint8`, `bool`, `address`,
  ...), laid out and accessed as a storage array element of that type. Empty for the
  per-element layout of a top-level struct's `uintN[N]` member. -/
  elemType : String := ""

structure StructDynamicArrayInfo where
  member : String
  solcType : String
  wordOffset : Nat
  elemType : String
  modelElemType : ParamType
  abiKind : SolidityAbi.ScalarKind
  elemStructId : Option Nat := none
  /-- The element type is outside this slice (a struct with `string`/`bytes` members, ...):
  only `.length` reads the array; every `push`, `pop`, whole-array copy and `delete` rejects, and
  so does every element unless `elemStructId` is set (the element is then a raw-slot struct). -/
  lengthOnly : Bool := false

/-- The rejection of an operation on a whole `lengthOnly` array: a struct member, or the unnamed
value of a mapping member. -/
def StructDynamicArrayInfo.lengthOnlyReason (info : StructDynamicArrayInfo) : String :=
  if info.member == "" then
    s!"a storage {info.solcType} mapping value is outside this slice except for .length"
  else
    let elements := if info.elemStructId.isSome then " and its elements" else ""
    s!"storage struct member {info.member} : {info.solcType} is outside this slice except for .length{elements}"

/-- `StructDynamicArrayInfo.lengthOnlyReason` of a state variable (`FieldInfo.dynamicArrayLengthOnly`). -/
def stateArrayLengthOnlyReason (name : String) : String :=
  s!"storage array {name} of structs with string or bytes members is outside this slice except " ++
    "for .length and its elements"

structure StructMappingInfo where
  member : String
  solcType : String
  wordOffset : Nat
  keyType : MappingKeyType
  valueWidth : Nat
  booleanValue : Bool := false
  valueStructId : Option Nat := none
  /-- For `mapping(K1 => mapping(K2 => ... V))`, the key types of the inner mappings, outermost
  first: indexing the member once yields the next inner mapping, whose slot is that of a member
  at offset 0, with the remaining key types. -/
  innerKeyTypes : List MappingKeyType := []
  /-- For a raw-slot struct member `mapping(K => T[])` (or a nested mapping to `T[]`): the value
  is a dynamic storage array whose length word is at the leaf slot `keccak256(key . mapSlot)`,
  so indexing the last key yields that array. -/
  valueDynamicArray : Option StructDynamicArrayInfo := none
  /-- For a raw-slot struct member mapping to `bytes` (`some false`) or `string` (`some true`):
  the value's header word is at the leaf slot, so indexing the last key yields the
  `SPath.bytesSlot` of a `bytes`/`string` struct member. -/
  valueBytes : Option Bool := none

structure RawStructSubStructInfo where
  member : String
  structId : Nat
  wordOffset : Nat

structure RawStructMemberInfo where
  member : String
  ty : String
  wordOffset : Nat
  byteOffset : Nat
  bitWidth : Nat
  isBool : Bool := false

structure RawStructBytesMemberInfo where
  member : String
  wordOffset : Nat
  isString : Bool

structure RawStructInfo where
  structId : Nat
  structName : String
  scalars : Array RawStructMemberInfo
  mappings : Array StructMappingInfo
  dynamicArrays : Array StructDynamicArrayInfo := #[]
  subStructs : Array RawStructSubStructInfo := #[]
  bytesMembers : Array RawStructBytesMemberInfo := #[]
  wordCount : Nat := 0
  /-- Members whose storage type is outside this slice. Each keeps the slot solc assigns it,
  so later members are placed correctly, and any access to it is rejected. Fixed-size array
  members are listed here too: only their elements are accessible (`fixedArrays`), so every
  whole-struct operation that requires no opaque member rejects them. -/
  opaqueMemberNames : Array String := #[]
  /-- The type of each opaque member that is a function or a fixed-size array of structs, `string`,
  `bytes`, mappings, functions or dynamic arrays, for the rejection of its uses. -/
  opaqueMemberTypes : Array (String × String) := #[]
  /-- Fixed-size array members `T[N]` of a value type `T`, laid out in place from a fresh slot
  as solc does; their elements are read and written at a computed index. -/
  fixedArrays : Array StructFixedArrayInfo := #[]

/-- The rejection of a use of an opaque member. -/
def RawStructInfo.opaqueMemberReason (info : RawStructInfo) (member : String) : String :=
  let reason := s!"{member} of {info.structName} has a storage type outside this slice"
  match info.opaqueMemberTypes.find? (·.1 == member) with
  | some (_, ty) => s!"{reason}: {ty}"
  | none => reason

/-- A fixed-size memory array `T[N] memory` with a scalar element `T`: a binding
holding a pointer to `N` consecutive words, without a length word. Every
binding of the same array value holds the same pointer, so writes through one
binding are visible through all others (Solidity's memory reference semantics). -/
structure FixedMemArray where
  pointer : String
  length : Nat
  elementType : String
  modelElementType : ParamType
  abiKind : SolidityAbi.ScalarKind

/-- Root ABI decode bindings for a `T[][] memory` root parameter. -/
structure NestedMemArrayRootDecode where
  offsetBinding : String
  headerBinding : String
  dataBinding : String
  nextFreeBinding : String
  rowIndexBinding : String
  rowOffsetBinding : String
  rowHeaderBinding : String
  rowLengthBinding : String
  rowDataBinding : String
  rowMemoryBinding : String
  rowNextFreeBinding : String
  elemPrefix : String

/-- A nested memory array `T[][] memory` (scalar `T`): mutable bindings holding
the outer pointer and its length. Each element is the pointer of a `T[]
memory` array; `new T[][](k)` points every element at the zero-length array
at `0x60`, as solc does. -/
structure NestedMemArray where
  pointer : String
  lengthBinding : String
  elementType : String
  modelElementType : ParamType
  abiKind : SolidityAbi.ScalarKind
  rootDecode : Option NestedMemArrayRootDecode := none

structure FlatStructLocal where
  structId : Nat
  structName : String
  members : Array (String × String × String)

inductive Ref where
  | expr (v : Val)
  | path (pre : Array Stmt) (p : SPath)
  | fixedElement (pre : Array Stmt) (path : SPath) (index : Expr)
  | structFixedArray (pre : Array Stmt) (path : SPath) (info : StructFixedArrayInfo)
  | structFixedElement (pre : Array Stmt) (path : SPath) (info : StructFixedArrayInfo) (index : Expr)
  | structMapping (pre : Array Stmt) (path : SPath) (info : StructMappingInfo)
  | structMappingElement (pre : Array Stmt) (path : SPath) (info : StructMappingInfo) (key : Expr)
  | structDynamicArray (pre : Array Stmt) (path : SPath) (info : StructDynamicArrayInfo)
  | structDynamicElement (pre : Array Stmt) (path : SPath) (info : StructDynamicArrayInfo) (index : Expr)
  | storageDynamicElement (pre : Array Stmt) (fieldName : String) (slotExpr : Expr) (elemTy : String) (index : Expr)
  | snapshot (elements : Array Expr)
  | mem (id : Nat) (pre : Array Stmt)
  | flatStruct (id : Nat)
  | abiArray (id memberIndex : Nat) (pre : Array Stmt)
  | abiBytesField (id memberIndex : Nat) (pre : Array Stmt)
  | abiElement (id memberIndex : Nat) (pointer : Expr) (inMemory : Bool) (pre : Array Stmt)
  | calldataBytes (id : Nat) (pre : Array Stmt)
  | scalarArray (id : Nat) (pre : Array Stmt)
  | fixedMemArray (id : Nat) (pre : Array Stmt)
  | nestedMemArray (id : Nat) (pre : Array Stmt)
  | state (name : String) (pre : Array Stmt)

structure AbiElementLocal where
  rootId : Nat
  memberIndex : Nat
  pointer : Expr
  inMemory : Bool

structure CalldataBytesParam where
  param : String
  offsetBinding : String
  headerBinding : String
  lengthBinding : String
  dataBinding : String
  isString : Bool := false
  inMemory : Bool := false
  memoryPointer : String := ""
  nextFreeBinding : String := ""
  copyIndexBinding : String := ""
  /-- The calldata data pointer was admitted by a signed tail check (solc's
  `access_calldata_tail`: a `bytes[]` element, a struct `bytes`/`string` member),
  so it may lie past `calldatasize` with length 0; via-IR's calldata-to-memory
  conversion then reverts (`calldataBytesConversionGuard`). -/
  signedTail : Bool := false

structure ScalarArrayParam where
  param : String
  elementType : String
  modelElementType : ParamType
  abiKind : SolidityAbi.ScalarKind
  inMemory : Bool
  offsetBinding : String := ""
  headerBinding : String := ""
  lengthBinding : String
  dataBinding : String := ""
  memoryPointer : String := ""
  nextFreeBinding : String := ""
  namePrefix : String := ""
  /-- The descriptor owns mutable `memoryPointer` / `lengthBinding` bindings,
  so assigning the array variable rebinds both (`T[] memory` reference
  semantics: the pointer changes, memory is never copied). -/
  reassignable : Bool := false
  /-- `S[] memory` of a flat scalar struct `S` (declaration id `some sid`):
  each element word is the pointer of a struct of `elemFields`, one word per
  member, as in solc's memory layout. `elementType` is then a non-type tag,
  so the scalar-element lowerings (conversions, encodings) reject it. -/
  elemStructId : Option Nat := none
  elemFields : List AbiSchema.ScalarField := []
  /-- `S[] memory` whose struct `S` has `string`/`bytes` members (`elemStructId`
  is set, `elemFields` empty): the element struct's ABI schema, every member a
  `scalar` or a `bytesField` whose word points to a length-prefixed buffer.
  Only allocation, whole-element copies from storage, `.length` and the root
  ABI return read such an array; element views and member accesses reject. -/
  elemDynMembers : Option (List AbiSchema.Member) := none

structure MemParam where
  structId : Nat
  param : String
  structName : String
  members : Array (String × String)
  staticTypes : Option (List ParamType) := none
  calldataLocation : Bool := false
  headBinding : String := ""
  schema : Option (List AbiSchema.Member) := none
  abiStem : String := ""
  /-- Whether `<abiStem>_memory` is a local pointer binding owned by this
  variable, so `s = rhs` and `delete s` rebind only `<abiStem>_memory`. -/
  reassignable : Bool := false
  /-- A root `S[]` parameter viewed as member `w` of the root argument tuple
  (tuple pointer 4, ABI offsets relative to it): `some w`, its head word. The
  schema is `w` unread placeholder words followed by the `structArray`
  member, so the struct-member array lowerings (`.abiArray`) apply unchanged.
  The identifier lowers to `.abiArray id w`, never to `.mem`. -/
  rootArrayWord : Option Nat := none
  /-- The element struct declaration of a root `S[]` parameter (`rootArrayWord`):
  the root tuple has no struct declaration to resolve it from. -/
  rootArrayStructId : Option Nat := none
  /-- Root allocation stem preserved across `.nestedStruct` projections and pointer copies so
  `structValueRefIds` recognizes co-aliased `MemParam` views in multi-return tuples. -/
  originAbiStem : String := ""
  /-- For a flat scalar `S memory` parameter that a reachable internal function writes: one
  local binding per member, materialized before the body is lowered from the ABI head words.
  Reads (`readAbiMember`) and writes then go through these locals, so a write in a helper is
  observed by the root and by later helpers. `none` keeps the read-only lowering. -/
  mutableBindings : Option (Array String) := none

def MemParam.effectiveOriginStem (m : MemParam) : String :=
  if m.originAbiStem != "" then m.originAbiStem
  else if m.abiStem != "" then m.abiStem
  else m.headBinding

inductive FnPtr where
  | direct (fnId : Nat)
  | branch (cond : Expr) (trueFnId : Nat) (falseFnId : Nat)

inductive CallArg where
  | scalar (value : Val)
  | memory (descriptor : MemParam) (pre : Array Stmt)
  | abiElement (bound : AbiElementLocal) (pre : Array Stmt)
  | scalarArray (descriptor : ScalarArrayParam) (pre : Array Stmt)
  | fixedMemArray (array : FixedMemArray) (pre : Array Stmt)
  | nestedMemArray (array : NestedMemArray) (pre : Array Stmt)
  | byteBuffer (buffer : EncodedBytes)
  | stringBuffer (buffer : EncodedBytes)
  | calldataBytes (descriptor : CalldataBytesParam) (pre : Array Stmt)
  | storagePath (structId : Nat) (path : SPath) (pre : Array Stmt)
      (allowStorageParam : Bool := true)
  /-- `byRef`: the argument is a caller's own memory struct local, not a struct built in the
  argument, so the helper must not write or return it (see `Env.byRefFlatStructs`).
  When `byRefBindings` is `some members`, the caller opted into scoped in-place mutation
  (e.g. a `while`-loop cursor struct) and shares its member variable bindings directly. -/
  | flatStruct (structId : Nat) (structName : String) (members : Array (String × String × Expr)) (pre : Array Stmt)
      (byRef : Bool) (byRefBindings : Option (Array (String × String × String)) := none)
  | storageBytes (target : String × Expr × Array Stmt) (isString : Bool)
  | storageDynamicArray (fieldName : String) (slotExpr : Expr) (elemTy : String) (elemStructId : Option Nat) (pre : Array Stmt)
  | storageFixedArray (path : SPath) (arrInfo? : Option StructFixedArrayInfo) (pre : Array Stmt)
  | fnPtr (ptr : FnPtr) (pre : Array Stmt)

structure FieldInfo where
  slot : Nat
  field : Field
  keyCount : Nat
  memberNames : Array String
  opaqueNames : Array String
  booleanMembers : Array String := #[]
  /-- Narrow signed (`int8`..`int248`) layout members with their bit width. -/
  signedMembers : Array (String × Nat) := #[]
  /-- `bytesN` (N < 32) layout members with their byte width `N`: the packed lane holds the
  value's `N` high bytes right-aligned (`fieldMemberLaneValue` / `memberRead` shift them). -/
  fixedBytesMembers : Array (String × Nat) := #[]
  structFixedArrays : Array StructFixedArrayInfo := #[]
  structMappings : Array StructMappingInfo := #[]
  structDynamicArrays : Array StructDynamicArrayInfo := #[]
  structBytesMembers : Array RawStructBytesMemberInfo := #[]
  subStructs : Array (String × Nat) := #[]
  structMembers : Array StructMember := #[]
  booleanScalar : Bool := false
  scalarMapping : Bool := false
  booleanMapping : Bool := false
  bytesStorage : Bool := false
  stringStorage : Bool := false
  dynamicArrayElemType : Option (String × ParamType × SolidityAbi.ScalarKind) := none
  dynamicArrayStructId : Option Nat := none
  /-- As `StructDynamicArrayInfo.lengthOnly`, of an array whose struct has `string`/`bytes`. -/
  dynamicArrayLengthOnly : Bool := false
  thirdKeyMapping : Option StructMappingInfo := none
  fixedArrayLength : Option Nat := none
  fixedArrayType : String := ""
  fixedArrayStructId : Option Nat := none

structure FnRec where
  contract : String
  name : String
  declId : Nat
  paramTypes : Array String

structure ProjRec where
  parameter : String
  member : String
  structName : String
  headWord : Nat
  modelParam : String

structure OpaqRec where
  field : String
  name : String
  solcType : String
  wordOffset : Nat
  byteOffset : Nat

structure SrcParam where
  name : String
  id : Nat

inductive AbiDecodeTypeItem where
  | scalar (ty : String) (pty : ParamType) (enumBound? : Option Nat)
  /-- A flat static struct: each member's name, type and, for an `enum`, its member count. -/
  | flatStruct (sid : Nat) (sName : String) (members : Array (String × String × Option Nat))
  | scalarArray (elemStr : String) (elemPty : ParamType) (abiKind : SolidityAbi.ScalarKind)
  | dynamicBytes (isString : Bool)
  /-- A struct with dynamic array members, decoded from memory by `AbiMemoryDecode`. -/
  | dynamicStruct (sid : Nat) (sName : String) (members : Array (String × String))
      (schema : List AbiSchema.Member)

instance : Inhabited AbiDecodeTypeItem := ⟨.dynamicBytes false⟩

inductive AbiDecodedValue where
  | scalar (ty : String) (pty : ParamType) (expr : Expr)
  | flatStruct (sid : Nat) (sName : String) (members : Array (String × String × Expr))
  | scalarArray (elemStr : String) (elemPty : ParamType) (abiKind : SolidityAbi.ScalarKind) (desc : ScalarArrayParam)
  | dynamicBytes (isString : Bool) (buf : EncodedBytes)
  /-- A memory struct materialized in solc's layout, with its complete schema. -/
  | dynamicStruct (descriptor : MemParam)

instance : Inhabited AbiDecodedValue := ⟨.scalar "" .uint256 (.literal 0)⟩

end Compiler.CompilationModel.SolidityImport
