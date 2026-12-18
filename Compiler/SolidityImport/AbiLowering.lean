import Compiler.CompilationModel
import Compiler.SolidityImport.SolidityAbi

namespace Compiler.CompilationModel.SolidityImport.AbiLowering

/-- ABI failure always reverts with zero bytes, including lazy field decoding
after an external call has populated EIP-211's return-data buffer. -/
def guard (condition : Expr) : Stmt := .ite condition [] [.revertEmpty]

/-- `validator_revert_t_<scalar>`: a non-canonical calldata or memory word
reverts with zero bytes. Covers unsigned widths, `address`, `bool`, `enum`,
signed `int8`..`int248` (`word == signextend(width, word)`), and left-aligned
`bytes1`..`bytes31` (zero low padding bytes). -/
def scalarValidationChecks (kind : SolidityAbi.ScalarKind) (value : Expr) : List Stmt :=
  match kind with
  | .int width =>
      if width.val < 31 then
        [guard (.eq value (.signextend (.literal width.val) value))]
      else []
  | .fixedBytes width =>
      let lowMask := 2 ^ (8 * (31 - width.val)) - 1
      [guard (.eq (.bitAnd value (.literal lowMask)) (.literal 0))]
  | _ =>
      let bound := SolidityAbi.scalarBound kind
      if bound < 2^256 then [guard (.lt value (.literal bound))] else []

/-- Source-compatible calldata tuple-head checks as executable model code.
The caller supplies a fresh binding name and a schema-checked head size/index.
This is a building block; generic parameter loading must not run a conflicting
decoder before this prelude when it is connected to imported entry points. -/
def tupleHead (binding : String) (rootHeadWords parameterIndex tupleHeadWords : Nat) : List Stmt :=
  let rawOffset := Expr.calldataload (.literal (4 + 32*parameterIndex))
  [ guard (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal (32*rootHeadWords))))
  , guard (.le rawOffset (.literal (2^64-1)))
  , .letVar binding (.add (.literal 4) rawOffset)
  , guard (.logicalNot (.slt (.sub .calldatasize (.localVar binding)) (.literal (32*tupleHeadWords)))) ]

/-- Source-compatible `bytes calldata` root parameter checks as executable model
code, matching `solc`'s `abi_decode_tuple` and `abi_decode_t_bytes_calldata_ptr`. -/
def bytesCalldataHead (offsetBinding headerBinding lengthBinding dataBinding : String)
    (rootHeadWords headOffset : Nat) : List Stmt :=
  [ guard (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal (32*rootHeadWords))))
  , .letVar offsetBinding (.calldataload (.literal headOffset))
  , guard (.le (.localVar offsetBinding) (.literal (2^64-1)))
  , .letVar headerBinding (.add (.literal 4) (.localVar offsetBinding))
  , guard (.slt (.add (.localVar headerBinding) (.literal 31)) .calldatasize)
  , .letVar lengthBinding (.calldataload (.localVar headerBinding))
  , guard (.le (.localVar lengthBinding) (.literal (2^64-1)))
  , .letVar dataBinding (.add (.localVar headerBinding) (.literal 32))
  , guard (.le (.add (.localVar dataBinding) (.localVar lengthBinding)) .calldatasize) ]

/-- Lazy calldata array header for statically sized elements. Invoke at the
source access, not at entry: source guards may precede malformed-array errors.
All three output names must be fresh and distinct. The schema must establish
positive `elementWords`; index bounds and scalar canonicality are separate.
Signed offset bounds deliberately permit backwards offsets, matching solc. -/
def staticArrayHead (tuplePointer : Expr) (memberWord elementWords : Nat)
    (addressBinding lengthBinding dataBinding : String) : List Stmt :=
  let relative := Expr.calldataload (.add tuplePointer (.literal (32*memberWord)))
  let available := Expr.sub (.sub .calldatasize tuplePointer) (.literal 31)
  [ guard (.slt relative available)
  , .letVar addressBinding (.add tuplePointer relative)
  , .letVar lengthBinding (.calldataload (.localVar addressBinding))
  , guard (.le (.localVar lengthBinding) (.literal (2^64-1)))
  , .letVar dataBinding (.add (.localVar addressBinding) (.literal 32))
  , guard (.logicalNot (.sgt (.localVar dataBinding)
      (.sub .calldatasize (.mul (.literal (32*elementWords)) (.localVar lengthBinding))))) ]

/-- Eager memory-array header checks. Unlike the calldata rule, allocation
failure produces Panic(0x41), before payload truncation is considered. This
returns the next free pointer in a fresh binding; materializing the array and
its static-struct elements remains separate. Names must be fresh and distinct. -/
def memoryStaticArrayHead (tuplePointer freePointer : Expr)
    (memberWord elementWords : Nat)
    (addressBinding lengthBinding dataBinding nextFreeBinding : String) : List Stmt :=
  let relative := Expr.calldataload (.add tuplePointer (.literal (32*memberWord)))
  let allocationGuard := fun condition =>
    Stmt.ite condition [] [.panicCode (.literal 0x41)]
  [ guard (.le relative (.literal (2^64-1)))
  , .letVar addressBinding (.add tuplePointer relative)
  , guard (.slt (.add (.localVar addressBinding) (.literal 31)) .calldatasize)
  , .letVar lengthBinding (.calldataload (.localVar addressBinding))
  , allocationGuard (.le (.localVar lengthBinding) (.literal (2^64-1)))
  , .letVar nextFreeBinding
      (.add freePointer (.mul (.literal 32) (.add (.localVar lengthBinding) (.literal 1))))
  , allocationGuard (.le (.localVar nextFreeBinding) (.literal (2^64-1)))
  , allocationGuard (.ge (.localVar nextFreeBinding) freePointer)
  , .letVar dataBinding (.add (.localVar addressBinding) (.literal 32))
  , guard (.le (.add (.localVar dataBinding)
      (.mul (.literal (32*elementWords)) (.localVar lengthBinding))) .calldatasize) ]

/-- Materialize an already validated array of flat static structs. Header
validation/allocation must have run first. The array contains pointers to
separately allocated structs, not inline struct words. The prefix must be fresh
against all source/parameter names; fields must come from a checked AST schema.
This helper owns the free-memory pointer at byte64 after the header allocation. -/
def materializeStaticStructArray (data length arrayPointer nextFree : Expr)
    (namePrefix : String) (fields : List SolidityAbi.ScalarKind) : List Stmt :=
  let index := namePrefix ++ "_index"
  let element := namePrefix ++ "_element"
  let next := namePrefix ++ "_next"
  let source := namePrefix ++ "_source"
  let allocationGuard := fun condition =>
    Stmt.ite condition [] [.panicCode (.literal 0x41)]
  let fieldStores := fields.zipIdx.flatMap fun (kind, i) =>
    let value := Expr.calldataload (.add (.localVar source) (.literal (32*i)))
    scalarValidationChecks kind value ++ [.mstore (.add (.localVar element) (.literal (32*i))) value]
  [ .mstore arrayPointer length
  , .mstore (.literal 64) nextFree
  , .forEach index length (
      [ .letVar source (.add data (.mul (.localVar index) (.literal (32*fields.length))))
      , guard (.logicalNot (.slt (.sub .calldatasize (.localVar source))
          (.literal (32*fields.length))))
      , .letVar element (.mload (.literal 64))
      , .letVar next (.add (.localVar element) (.literal (32*fields.length)))
      , allocationGuard (.le (.localVar next) (.literal (2^64-1)))
      , allocationGuard (.ge (.localVar next) (.localVar element))
      , .mstore (.literal 64) (.localVar next)
      , .mstore (.add (.add arrayPointer (.literal 32))
          (.mul (.localVar index) (.literal 32))) (.localVar element)
      ] ++ fieldStores) ]

/-- Legacy codegen's cleanup of a calldata element word that it copies to memory
(solc's `cleanup_t_*`): mask to the low `N` bits for `uintN` and `address`, keep the
high bytes of a right-padded `bytesN` (`rightPadMask` is its nonzero low-byte mask),
`iszero(iszero(x))` for `bool`; a full-word element is unchanged. -/
def legacyCleanScalar (kind : SolidityAbi.ScalarKind) (rightPadMask : Nat) (value : Expr) : Expr :=
  if rightPadMask != 0 then .bitAnd value (.literal (2^256 - 1 - rightPadMask))
  else match kind with
    | .bool => .logicalNot (.logicalNot value)
    | .bytes32 => value
    | .int width => if width.val < 31 then .signextend (.literal width.val) value else value
    | .fixedBytes width => .bitAnd value (.literal (2^256 - 2^(8 * (31 - width.val))))
    | .enum _ => .bitAnd value (.literal 255)
    | kind =>
        let bound := SolidityAbi.scalarBound kind
        if bound < 2^256 then .bitAnd value (.literal (bound - 1)) else value

/-- `legacyCleanScalar` changes some word: the element is narrower than a full word. -/
def legacyCleanNarrows (kind : SolidityAbi.ScalarKind) (rightPadMask : Nat) : Bool :=
  rightPadMask != 0 || match kind with
    | .bytes32 => false
    | .int width => width.val < 31
    | .fixedBytes _ => true
    | kind => SolidityAbi.scalarBound kind < 2^256

/-- Fill a validated scalar-array allocation. Unlike an array of structs,
scalar elements occupy the array payload directly, without element pointers.
With `legacyClean`, each element is cleaned (`legacyCleanScalar`) instead of
validated: the legacy pipeline's calldata-to-memory array copy truncates an
out-of-range element where via-IR's (and every ABI decoder) reverts. -/
def materializeStaticScalarArray (data length arrayPointer nextFree : Expr)
    (namePrefix : String) (kind : SolidityAbi.ScalarKind) (rightPadMask : Nat := 0)
    (legacyClean : Bool := false) : List Stmt :=
  let index := namePrefix ++ "_index"
  let value := Expr.calldataload (.add data (.mul (.localVar index) (.literal 32)))
  let value := if legacyClean then legacyCleanScalar kind rightPadMask value else value
  let checks :=
    if legacyClean then []
    else if rightPadMask != 0 then
      [guard (.eq (.bitAnd value (.literal rightPadMask)) (.literal 0))]
    else scalarValidationChecks kind value
  [.mstore arrayPointer length,
   .mstore (.literal 64) nextFree,
   .forEach index length (checks ++
     [.mstore (.add (.add arrayPointer (.literal 32))
       (.mul (.localVar index) (.literal 32))) value])]

/-- Source-compatible `T[] calldata` root parameter checks as executable model
code, matching `solc`'s `abi_decode_tuple` and `abi_decode_t_array_*_calldata_ptr`.
`elementWords` is the static element size in words: 1 for scalars, the field
count for an array of flat static structs (`S[] calldata`). -/
def scalarArrayCalldataHead (offsetBinding headerBinding lengthBinding dataBinding : String)
    (rootHeadWords headOffset : Nat) (elementWords : Nat := 1) : List Stmt :=
  [ guard (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal (32*rootHeadWords))))
  , .letVar offsetBinding (.calldataload (.literal headOffset))
  , guard (.le (.localVar offsetBinding) (.literal (2^64-1)))
  , .letVar headerBinding (.add (.literal 4) (.localVar offsetBinding))
  , guard (.slt (.add (.localVar headerBinding) (.literal 31)) .calldatasize)
  , .letVar lengthBinding (.calldataload (.localVar headerBinding))
  , guard (.le (.localVar lengthBinding) (.literal (2^64-1)))
  , .letVar dataBinding (.add (.localVar headerBinding) (.literal 32))
  , guard (.le (.add (.localVar dataBinding)
      (.mul (.localVar lengthBinding) (.literal (32*elementWords)))) .calldatasize) ]

/-- Source-compatible `T[] memory` root parameter header checks and materialization,
matching `solc`'s `abi_decode_t_array_*_memory_ptr`. -/
def scalarArrayMemoryHead
    (memoryPointer offsetBinding headerBinding lengthBinding dataBinding nextFreeBinding namePrefix : String)
    (rootHeadWords headOffset : Nat) (kind : SolidityAbi.ScalarKind) (rightPadMask : Nat := 0) : List Stmt :=
  let freePointer := Expr.localVar memoryPointer
  let allocationGuard := fun condition =>
    Stmt.ite condition [] [.panicCode (.literal 0x41)]
  [ guard (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal (32*rootHeadWords))))
  , .letVar offsetBinding (.calldataload (.literal headOffset))
  , guard (.le (.localVar offsetBinding) (.literal (2^64-1)))
  , .letVar headerBinding (.add (.literal 4) (.localVar offsetBinding))
  , guard (.slt (.add (.localVar headerBinding) (.literal 31)) .calldatasize)
  , .letVar lengthBinding (.calldataload (.localVar headerBinding))
  , allocationGuard (.le (.localVar lengthBinding) (.literal (2^64-1)))
  , .letVar memoryPointer (.mload (.literal 64))
  , .letVar nextFreeBinding
      (.add freePointer (.mul (.literal 32) (.add (.localVar lengthBinding) (.literal 1))))
  , allocationGuard (.le (.localVar nextFreeBinding) (.literal (2^64-1)))
  , allocationGuard (.ge (.localVar nextFreeBinding) freePointer)
  , .letVar dataBinding (.add (.localVar headerBinding) (.literal 32))
  , guard (.le (.add (.localVar dataBinding) (.mul (.localVar lengthBinding) (.literal 32))) .calldatasize) ] ++
  materializeStaticScalarArray (.localVar dataBinding) (.localVar lengthBinding)
    freePointer (.localVar nextFreeBinding) namePrefix kind rightPadMask

/-- Source-compatible `T[][] memory` root parameter header checks and materialization,
matching `solc`'s `abi_decode_t_array$_t_array$_t_<T>_$dyn_memory_ptr_$dyn_memory_ptr`.
Matches both `via-IR` and `legacy` pipelines (`0.8.28` and `0.8.34`): eager outer and
per-row allocation (`Panic(0x41)` on length or free-pointer overflow before payload
truncation checks), 64-bit relative row offsets from the outer array data start,
per-row distinct memory materialization, and canonical scalar element validation. -/
def nestedScalarArrayMemoryHead
    (memoryPointer offsetBinding headerBinding lengthBinding dataBinding nextFreeBinding
      rowIndexBinding rowOffsetBinding rowHeaderBinding rowLengthBinding rowDataBinding
      rowMemoryBinding rowNextFreeBinding elemPrefix : String)
    (rootHeadWords headOffset : Nat) (kind : SolidityAbi.ScalarKind) (rightPadMask : Nat := 0) :
    List Stmt :=
  let freePointer := Expr.localVar memoryPointer
  let allocationGuard := fun condition =>
    Stmt.ite condition [] [.panicCode (.literal 0x41)]
  let rowPtr := Expr.localVar rowMemoryBinding
  [ guard (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal (32*rootHeadWords))))
  , .letVar offsetBinding (.calldataload (.literal headOffset))
  , guard (.le (.localVar offsetBinding) (.literal (2^64-1)))
  , .letVar headerBinding (.add (.literal 4) (.localVar offsetBinding))
  , guard (.slt (.add (.localVar headerBinding) (.literal 31)) .calldatasize)
  , .letVar lengthBinding (.calldataload (.localVar headerBinding))
  , allocationGuard (.le (.localVar lengthBinding) (.literal (2^64-1)))
  , .letVar memoryPointer (.mload (.literal 64))
  , .letVar nextFreeBinding
      (.add freePointer (.mul (.literal 32) (.add (.localVar lengthBinding) (.literal 1))))
  , allocationGuard (.le (.localVar nextFreeBinding) (.literal (2^64-1)))
  , allocationGuard (.ge (.localVar nextFreeBinding) freePointer)
  , .mstore freePointer (.localVar lengthBinding)
  , .mstore (.literal 64) (.localVar nextFreeBinding)
  , .letVar dataBinding (.add (.localVar headerBinding) (.literal 32))
  , guard (.le (.add (.localVar dataBinding) (.mul (.localVar lengthBinding) (.literal 32))) .calldatasize)
  , .forEach rowIndexBinding (.localVar lengthBinding) (
      [ .letVar rowOffsetBinding (.calldataload (.add (.localVar dataBinding) (.mul (.localVar rowIndexBinding) (.literal 32))))
      , guard (.le (.localVar rowOffsetBinding) (.literal (2^64-1)))
      , .letVar rowHeaderBinding (.add (.localVar dataBinding) (.localVar rowOffsetBinding))
      , guard (.slt (.add (.localVar rowHeaderBinding) (.literal 31)) .calldatasize)
      , .letVar rowLengthBinding (.calldataload (.localVar rowHeaderBinding))
      , allocationGuard (.le (.localVar rowLengthBinding) (.literal (2^64-1)))
      , .letVar rowMemoryBinding (.mload (.literal 64))
      , .letVar rowNextFreeBinding
          (.add rowPtr (.mul (.literal 32) (.add (.localVar rowLengthBinding) (.literal 1))))
      , allocationGuard (.le (.localVar rowNextFreeBinding) (.literal (2^64-1)))
      , allocationGuard (.ge (.localVar rowNextFreeBinding) rowPtr)
      , .letVar rowDataBinding (.add (.localVar rowHeaderBinding) (.literal 32))
      , guard (.le (.add (.localVar rowDataBinding) (.mul (.localVar rowLengthBinding) (.literal 32))) .calldatasize)
      ] ++
      materializeStaticScalarArray (.localVar rowDataBinding) (.localVar rowLengthBinding)
        rowPtr (.localVar rowNextFreeBinding) elemPrefix kind rightPadMask ++
      [ .mstore (.add (.add freePointer (.literal 32)) (.mul (.localVar rowIndexBinding) (.literal 32))) rowPtr ]) ]

/-- Source-compatible `bytes memory` / `string memory` root parameter checks as
executable model code, matching `solc`'s `abi_decode_t_bytes_memory_ptr`. -/
def bytesMemoryHead
    (memoryPointer offsetBinding headerBinding lengthBinding dataBinding nextFreeBinding copyIndexBinding : String)
    (rootHeadWords headOffset : Nat) : List Stmt :=
  let freePointer := Expr.localVar memoryPointer
  let allocationGuard := fun condition =>
    Stmt.ite condition [] [.panicCode (.literal 0x41)]
  let alignedSize := Expr.bitAnd
    (.add (.add (.localVar lengthBinding) (.literal 32)) (.literal 31))
    (.bitNot (.literal 31))
  let wordCount := Expr.div (.add (.localVar lengthBinding) (.literal 31)) (.literal 32)
  [ guard (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal (32*rootHeadWords))))
  , .letVar offsetBinding (.calldataload (.literal headOffset))
  , guard (.le (.localVar offsetBinding) (.literal (2^64-1)))
  , .letVar headerBinding (.add (.literal 4) (.localVar offsetBinding))
  , guard (.slt (.add (.localVar headerBinding) (.literal 31)) .calldatasize)
  , .letVar lengthBinding (.calldataload (.localVar headerBinding))
  , allocationGuard (.le (.localVar lengthBinding) (.literal (2^64-1)))
  , .letVar memoryPointer (.mload (.literal 64))
  , .letVar nextFreeBinding (.add freePointer alignedSize)
  , allocationGuard (.le (.localVar nextFreeBinding) (.literal (2^64-1)))
  , allocationGuard (.ge (.localVar nextFreeBinding) freePointer)
  , .letVar dataBinding (.add (.localVar headerBinding) (.literal 32))
  , guard (.le (.add (.localVar dataBinding) (.localVar lengthBinding)) .calldatasize)
  , .mstore freePointer (.localVar lengthBinding)
  , .mstore (.literal 64) (.localVar nextFreeBinding)
  , .forEach copyIndexBinding wordCount
      [.mstore (.add (.add freePointer (.literal 32)) (.mul (.localVar copyIndexBinding) (.literal 32)))
        (.calldataload (.add (.localVar dataBinding) (.mul (.localVar copyIndexBinding) (.literal 32))))]
  , .mstore (.add (.add freePointer (.literal 32)) (.localVar lengthBinding)) (.literal 0) ]

/-- Allocate and materialize a calldata scalar array into memory when passed to a
`T[] memory` helper parameter: validated (via-IR) or cleaned (`legacyClean`). -/
def materializeCalldataScalarArray (data length : Expr)
    (arrayPointerBinding nextFreeBinding namePrefix : String)
    (kind : SolidityAbi.ScalarKind) (rightPadMask : Nat := 0) (legacyClean : Bool := false) : List Stmt :=
  let allocationGuard := fun condition =>
    Stmt.ite condition [] [.panicCode (.literal 0x41)]
  [ .letVar arrayPointerBinding (.mload (.literal 64))
  , allocationGuard (.le length (.literal (2^64-1)))
  , .letVar nextFreeBinding
      (.add (.localVar arrayPointerBinding) (.mul (.literal 32) (.add length (.literal 1))))
  , allocationGuard (.le (.localVar nextFreeBinding) (.literal (2^64-1)))
  , allocationGuard (.ge (.localVar nextFreeBinding) (.localVar arrayPointerBinding)) ] ++
  materializeStaticScalarArray data length (.localVar arrayPointerBinding) (.localVar nextFreeBinding) namePrefix kind rightPadMask legacyClean

/-- Eager memory materialization of the `bytes` whose offset (relative to
`tuplePointer`) is the word at `slot`, matching `solc`'s
`abi_decode_t_bytes_memory_ptr`: a struct member or a `bytes[]` element. -/
def memoryBytesAt (tuplePointer slot : Expr)
    (bytesPointer headerBinding lengthBinding dataBinding nextFreeBinding copyIndexBinding : String) : List Stmt :=
  let freePointer := Expr.localVar bytesPointer
  let allocationGuard := fun condition =>
    Stmt.ite condition [] [.panicCode (.literal 0x41)]
  let alignedSize := Expr.bitAnd
    (.add (.add (.localVar lengthBinding) (.literal 32)) (.literal 31))
    (.bitNot (.literal 31))
  let wordCount := Expr.div (.add (.localVar lengthBinding) (.literal 31)) (.literal 32)
  let relative := Expr.calldataload slot
  [ guard (.le relative (.literal (2^64-1)))
  , .letVar headerBinding (.add tuplePointer relative)
  , guard (.slt (.add (.localVar headerBinding) (.literal 31)) .calldatasize)
  , .letVar lengthBinding (.calldataload (.localVar headerBinding))
  , allocationGuard (.le (.localVar lengthBinding) (.literal (2^64-1)))
  , .letVar bytesPointer (.mload (.literal 64))
  , .letVar nextFreeBinding (.add freePointer alignedSize)
  , allocationGuard (.le (.localVar nextFreeBinding) (.literal (2^64-1)))
  , allocationGuard (.ge (.localVar nextFreeBinding) freePointer)
  , .letVar dataBinding (.add (.localVar headerBinding) (.literal 32))
  , guard (.le (.add (.localVar dataBinding) (.localVar lengthBinding)) .calldatasize)
  , .mstore freePointer (.localVar lengthBinding)
  , .mstore (.literal 64) (.localVar nextFreeBinding)
  , .forEach copyIndexBinding wordCount
      [.mstore (.add (.add freePointer (.literal 32)) (.mul (.localVar copyIndexBinding) (.literal 32)))
        (.calldataload (.add (.localVar dataBinding) (.mul (.localVar copyIndexBinding) (.literal 32))))]
  , .mstore (.add (.add freePointer (.literal 32)) (.localVar lengthBinding)) (.literal 0) ]

/-- `memoryBytesAt` for the `bytes` member at word `memberWord` of a dynamic struct. -/
def memoryBytesField (tuplePointer : Expr) (memberWord : Nat)
    (bytesPointer headerBinding lengthBinding dataBinding nextFreeBinding copyIndexBinding : String) : List Stmt :=
  memoryBytesAt tuplePointer (.add tuplePointer (.literal (32*memberWord)))
    bytesPointer headerBinding lengthBinding dataBinding nextFreeBinding copyIndexBinding

/-- Lazy calldata `bytes` tail checks for the offset word at `slot`, relative
to `tuplePointer`, matching `solc`'s `access_calldata_tail_t_bytes_calldata_ptr`:
a struct member or a `bytes[] calldata` element (`tuplePointer` = array data). -/
def calldataBytesTailAt (tuplePointer slot : Expr)
    (addressBinding lengthBinding dataBinding : String) : List Stmt :=
  let relative := Expr.calldataload slot
  let available := Expr.sub (.sub .calldatasize tuplePointer) (.literal 31)
  [ guard (.slt relative available)
  , .letVar addressBinding (.add tuplePointer relative)
  , .letVar lengthBinding (.calldataload (.localVar addressBinding))
  , guard (.le (.localVar lengthBinding) (.literal (2^64-1)))
  , .letVar dataBinding (.add (.localVar addressBinding) (.literal 32))
  , guard (.logicalNot (.sgt (.localVar dataBinding)
      (.sub .calldatasize (.localVar lengthBinding)))) ]

/-- Lazy calldata `bytes` member header checks at a struct member word,
matching `solc`'s `calldata_struct_member_access` and `abi_decode_t_bytes_calldata_ptr`. -/
def calldataBytesFieldHead (tuplePointer : Expr) (memberWord : Nat)
    (addressBinding lengthBinding dataBinding : String) : List Stmt :=
  calldataBytesTailAt tuplePointer (.add tuplePointer (.literal (32*memberWord)))
    addressBinding lengthBinding dataBinding

/-- Lazy calldata nested dynamic struct pointer check at a parent struct member word,
matching `solc`'s `calldata_struct_member_access` for dynamic structs. -/
def nestedStructCalldataHead (tuplePointer : Expr) (memberWord subHeadWords : Nat)
    (addressBinding : String) : List Stmt :=
  let relative := Expr.calldataload (.add tuplePointer (.literal (32*memberWord)))
  let available := Expr.sub (.sub .calldatasize tuplePointer) (.literal (32*subHeadWords - 1))
  [ guard (.slt relative available)
  , .letVar addressBinding (.add tuplePointer relative) ]

/-- Eager calldata head check for a nested dynamic struct inside a memory struct decoder,
matching `solc`'s `abi_decode_t_struct_*_memory_ptr`. -/
def memoryNestedStructHead (tuplePointer : Expr) (memberWord subHeadWords : Nat)
    (addressBinding : String) : List Stmt :=
  let relative := Expr.calldataload (.add tuplePointer (.literal (32*memberWord)))
  [ guard (.le relative (.literal (2^64-1)))
  , .letVar addressBinding (.add tuplePointer relative)
  , guard (.logicalNot (.slt (.sub .calldatasize (.localVar addressBinding))
      (.literal (32*subHeadWords)))) ]

/-- Solidity 0.7.6 ABI coder v1 `bytes memory` root parameter decoding: inclusive
`2^32` offset and length bounds, empty-data (`0x`) revert on any decode failure
(never `Panic(0x41)`), word-rounded allocation at the free-memory pointer, and an
unaligned zero word written at `data + length` to clear trailing padding bytes,
matching `solc 0.7.6` coder v1 bytecode. -/
def legacyBytesMemoryHead
    (memoryPointer offsetBinding headerBinding lengthBinding dataBinding nextFreeBinding
      copyIndexBinding : String) (rootHeadWords headOffset : Nat) : List Stmt :=
  let pointer := Expr.localVar memoryPointer
  let length := Expr.localVar lengthBinding
  let data := Expr.add pointer (.literal 32)
  let rounded := Expr.bitAnd (.add length (.literal 31)) (.bitNot (.literal 31))
  [ guard (.ge .calldatasize (.literal (4 + 32 * rootHeadWords)))
  , .letVar offsetBinding (.calldataload (.literal headOffset))
  , guard (.le (.localVar offsetBinding) (.literal (2^32)))
  , .letVar headerBinding (.add (.literal 4) (.localVar offsetBinding))
  , guard (.le (.add (.localVar headerBinding) (.literal 32)) .calldatasize)
  , .letVar lengthBinding (.calldataload (.localVar headerBinding))
  , .letVar dataBinding (.add (.localVar headerBinding) (.literal 32))
  , guard (.le length (.literal (2^32)))
  , guard (.le (.add (.localVar dataBinding) length) .calldatasize)
  , .letVar memoryPointer (.mload (.literal 64))
  , .letVar nextFreeBinding (.add data rounded)
  , .mstore (.literal 64) (.localVar nextFreeBinding)
  , .mstore pointer length
  , .forEach copyIndexBinding (.div (.add length (.literal 31)) (.literal 32))
      [.mstore (.add data (.mul (.localVar copyIndexBinding) (.literal 32)))
        (.calldataload (.add (.localVar dataBinding)
          (.mul (.localVar copyIndexBinding) (.literal 32))))]
  , .mstore (.add data length) (.literal 0) ]

end Compiler.CompilationModel.SolidityImport.AbiLowering
