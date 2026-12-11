import Compiler.SolidityImport.AbiSchema
import Compiler.SolidityImport.AbiLowering

namespace Compiler.CompilationModel.SolidityImport.AbiMemoryDecode
open AbiSchema AbiLowering

/-!
`abi.decode(data, (S))` of a schema-checked dynamic struct from a `bytes memory`
buffer, as executable model code matching solc's `abi_decode_*_fromMemory`
functions: signed remaining-size checks against the buffer end, 64-bit offset
bounds, eager allocation (`Panic(0x41)` on length or free-pointer overflow)
before the payload-truncation check, and a zero-byte revert for every other
malformation. The struct is materialized in solc's memory layout, so the
importer's memory readers and ABI encoder apply unchanged.
-/

/-- Members decoded from memory here: unsigned scalars and dynamic arrays of
unsigned scalars or of flat scalar structs. -/
def supportedMember : Member → Bool
  | .scalar _ | .scalarArray _ | .structArray _ _ => true
  | .bytesField _ _ | .nestedStruct _ _ _ _ _ | .bytesArray _ | .dynStructArray _ _ _ => false

/-- Members `abi.decode` decodes from memory: `supportedMember`s, `bytes` members, and arrays
of structs whose members are unsigned scalars and `bytes` (`dynStructArray`). The wider set
is used by `abi.decode` alone; struct results and other decoders keep `supportedMember`. -/
def decodeSupportedMember : Member → Bool
  | .bytesField _ isString => !isString
  | .dynStructArray _ _ elements => elements.all fun
      | .scalar _ => true
      | .bytesField _ isString => !isString
      | _ => false
  | member => supportedMember member

/-- Every generated name and statement. Names must be reserved by the importer. -/
structure Plan where
  memoryPointer : String
  names : List String
  body : List Stmt
  deriving Inhabited

private def allocationGuard (condition : Expr) : Stmt :=
  .ite condition [] [.panicCode (.literal 0x41)]

/-- solc's `allocate_memory(size)` for a word-multiple `size`. -/
def allocate (pointer next : String) (size : Expr) : List Stmt :=
  [ .letVar pointer (.mload (.literal 64))
  , .letVar next (.add (.localVar pointer) size)
  , allocationGuard (.le (.localVar next) (.literal (2^64-1)))
  , allocationGuard (.ge (.localVar next) (.localVar pointer))
  , .mstore (.literal 64) (.localVar next) ]

/-- `validator_revert_t_<scalar>`: a non-canonical word reverts with no data. -/
def scalarChecks (kind : SolidityAbi.ScalarKind) (value : Expr) : List Stmt :=
  let bound := SolidityAbi.scalarBound kind
  if bound < 2^256 then [guard (.lt value (.literal bound))] else []

/-- `abi_decode_t_struct_fromMemory` of a flat static struct at `head`: the
remaining-size check, a fresh allocation bound to `pointer`, and every field
validated and stored in declaration order. -/
def flatStruct (head dataEnd : Expr) (pointer next : String)
    (fields : List SolidityAbi.ScalarKind) : List Stmt :=
  [guard (.logicalNot (.slt (.sub dataEnd head) (.literal (32*fields.length))))] ++
  allocate pointer next (.literal (32*fields.length)) ++
  fields.zipIdx.flatMap fun (kind, i) =>
    let value := Expr.mload (.add head (.literal (32*i)))
    scalarChecks kind value ++ [.mstore (.add (.localVar pointer) (.literal (32*i))) value]

/-- Names bound by `array` for the member stem `stem`. -/
def arrayNames (stem : String) : List String :=
  [stem ++ "_offset", stem ++ "_header", stem ++ "_length", stem ++ "_memory",
   stem ++ "_next", stem ++ "_data", stem ++ "_index", stem ++ "_source",
   stem ++ "_element", stem ++ "_element_next"]

/-- `abi_decode_t_array_fromMemory` of the dynamic array whose offset is the
member word `memberWord` of the struct at `head`. `fields` is `none` for a
scalar array of `kind` and the element fields for an array of flat structs,
whose payload holds pointers to separately allocated elements. -/
def array (head dataEnd : Expr) (memberWord : Nat) (stem : String)
    (kind : SolidityAbi.ScalarKind) (fields : Option (List SolidityAbi.ScalarKind)) :
    List Stmt :=
  let offset := Expr.localVar (stem ++ "_offset")
  let header := Expr.localVar (stem ++ "_header")
  let length := Expr.localVar (stem ++ "_length")
  let arrayPointer := Expr.localVar (stem ++ "_memory")
  let data := Expr.localVar (stem ++ "_data")
  let index := Expr.localVar (stem ++ "_index")
  let elementWords := match fields with
    | some fields => fields.length
    | none => 1
  let slot := Expr.add (.add arrayPointer (.literal 32)) (.mul index (.literal 32))
  let body : List Stmt := match fields with
    | none =>
        let value := Expr.mload (.add data (.mul index (.literal 32)))
        scalarChecks kind value ++ [.mstore slot value]
    | some fields =>
        [.letVar (stem ++ "_source") (.add data (.mul index (.literal (32*fields.length))))] ++
        flatStruct (.localVar (stem ++ "_source")) dataEnd (stem ++ "_element")
          (stem ++ "_element_next") fields ++
        [.mstore slot (.localVar (stem ++ "_element"))]
  [ .letVar (stem ++ "_offset") (.mload (.add head (.literal (32*memberWord))))
  , guard (.le offset (.literal (2^64-1)))
  , .letVar (stem ++ "_header") (.add head offset)
  , guard (.slt (.add header (.literal 31)) dataEnd)
  , .letVar (stem ++ "_length") (.mload header)
  , allocationGuard (.le length (.literal (2^64-1))) ] ++
  allocate (stem ++ "_memory") (stem ++ "_next") (.add (.mul length (.literal 32)) (.literal 32)) ++
  [ .mstore arrayPointer length
  , .letVar (stem ++ "_data") (.add header (.literal 32))
  , guard (.logicalNot (.gt (.add data (.mul length (.literal (32*elementWords)))) dataEnd))
  , .forEach (stem ++ "_index") length body ]

/-- Names bound by `bytesAt` for the stem `stem`. -/
def bytesNames (stem : String) : List String :=
  [stem ++ "_offset", stem ++ "_header", stem ++ "_length", stem ++ "_memory", stem ++ "_next",
   stem ++ "_data", stem ++ "_index"]

/-- `abi_decode_t_bytes_memory_ptr_fromMemory` of the `bytes` whose offset, relative to
`head`, is the word at `slot`: the 64-bit offset bound, the signed `offset + 31 < end`
check, the length, the allocation (`Panic(0x41)` past `2^64 - 1` or on free-pointer
overflow) of the length word and the rounded payload, the length stored, the
`src + length <= end` check, then the payload copied and the 32 bytes after it cleared
(solc's `copy_memory_to_memory_with_cleanup`). The pointer is `stem_memory`. -/
def bytesAt (head slot dataEnd : Expr) (stem : String) : List Stmt :=
  let offset := Expr.localVar (stem ++ "_offset")
  let header := Expr.localVar (stem ++ "_header")
  let length := Expr.localVar (stem ++ "_length")
  let pointer := Expr.localVar (stem ++ "_memory")
  let data := Expr.localVar (stem ++ "_data")
  let index := Expr.localVar (stem ++ "_index")
  let rounded := Expr.bitAnd (.add length (.literal 31)) (.bitNot (.literal 31))
  [ .letVar (stem ++ "_offset") (.mload slot)
  , guard (.le offset (.literal (2^64-1)))
  , .letVar (stem ++ "_header") (.add head offset)
  , guard (.slt (.add header (.literal 31)) dataEnd)
  , .letVar (stem ++ "_length") (.mload header)
  , allocationGuard (.le length (.literal (2^64-1))) ] ++
  allocate (stem ++ "_memory") (stem ++ "_next") (.add rounded (.literal 32)) ++
  [ .mstore pointer length
  , .letVar (stem ++ "_data") (.add header (.literal 32))
  , guard (.logicalNot (.gt (.add data length) dataEnd))
  , .forEach (stem ++ "_index") (.div (.add length (.literal 31)) (.literal 32))
      [.mstore (.add (.add pointer (.literal 32)) (.mul index (.literal 32)))
        (.mload (.add data (.mul index (.literal 32))))]
  , .mstore (.add (.add pointer (.literal 32)) length) (.literal 0) ]

/-- Names bound by `dynStructArray` for the member stem `stem` and its elements. -/
def dynStructArrayNames (stem : String) (elements : List Member) : List String :=
  [stem ++ "_offset", stem ++ "_header", stem ++ "_length", stem ++ "_memory",
   stem ++ "_next", stem ++ "_data", stem ++ "_index", stem ++ "_head", stem ++ "_source",
   stem ++ "_element", stem ++ "_element_next"] ++
  elements.zipIdx.flatMap fun (member, j) =>
    match member with
    | .bytesField _ _ => bytesNames (stem ++ "_bytes" ++ toString j)
    | _ => []

/-- `abi_decode_t_array$_t_struct$_S_$dyn_memory_ptr_fromMemory` of an array of structs with
scalar and `bytes` members, whose offset is the member word `memberWord` of the struct at
`head`: the 64-bit offset bound, the signed `offset + 31 < end` check, the length, the
allocation of the length word and one pointer word per element (`Panic(0x41)`), the length
stored, the `data + 32 * length <= end` check; then per element its 64-bit inner offset
bound (relative to the array data), the struct's remaining-size check, a fresh allocation,
and its members in declaration order: scalars validated, `bytes` decoded by `bytesAt`. -/
def dynStructArray (head dataEnd : Expr) (memberWord : Nat) (stem : String)
    (elements : List Member) : List Stmt :=
  let offset := Expr.localVar (stem ++ "_offset")
  let header := Expr.localVar (stem ++ "_header")
  let length := Expr.localVar (stem ++ "_length")
  let arrayPointer := Expr.localVar (stem ++ "_memory")
  let data := Expr.localVar (stem ++ "_data")
  let index := Expr.localVar (stem ++ "_index")
  let inner := Expr.localVar (stem ++ "_head")
  let source := Expr.localVar (stem ++ "_source")
  let element := Expr.localVar (stem ++ "_element")
  let slot := Expr.add (.add arrayPointer (.literal 32)) (.mul index (.literal 32))
  let members : List Stmt := elements.zipIdx.flatMap fun (member, j) =>
    let destination := Expr.add element (.literal (32*j))
    match member with
    | .scalar field =>
        let value := Expr.mload (.add source (.literal (32*j)))
        scalarChecks field.kind value ++ [.mstore destination value]
    | .bytesField _ _ =>
        let bytesStem := stem ++ "_bytes" ++ toString j
        bytesAt source (.add source (.literal (32*j))) dataEnd bytesStem ++
          [.mstore destination (.localVar (bytesStem ++ "_memory"))]
    | _ => [.revertEmpty]
  let body : List Stmt :=
    [ .letVar (stem ++ "_head") (.mload (.add data (.mul index (.literal 32))))
    , guard (.le inner (.literal (2^64-1)))
    , .letVar (stem ++ "_source") (.add data inner)
    , guard (.logicalNot (.slt (.sub dataEnd source) (.literal (32*elements.length)))) ] ++
    allocate (stem ++ "_element") (stem ++ "_element_next") (.literal (32*elements.length)) ++
    members ++ [.mstore slot element]
  [ .letVar (stem ++ "_offset") (.mload (.add head (.literal (32*memberWord))))
  , guard (.le offset (.literal (2^64-1)))
  , .letVar (stem ++ "_header") (.add head offset)
  , guard (.slt (.add header (.literal 31)) dataEnd)
  , .letVar (stem ++ "_length") (.mload header)
  , allocationGuard (.le length (.literal (2^64-1))) ] ++
  allocate (stem ++ "_memory") (stem ++ "_next") (.add (.mul length (.literal 32)) (.literal 32)) ++
  [ .mstore arrayPointer length
  , .letVar (stem ++ "_data") (.add header (.literal 32))
  , guard (.logicalNot (.gt (.add data (.mul length (.literal 32))) dataEnd))
  , .forEach (stem ++ "_index") length body ]

/-- `abi_decode_tuple_t_struct_fromMemory(base, dataEnd)` for a buffer already
checked to hold one head word: the struct offset, the struct's head size, a
fresh allocation bound to `stem_memory`, and every member in declaration order.
Only `supportedMember`s are decoded; the importer rejects every other schema. -/
def materialize (base dataEnd : Expr) (stem : String) (schema : List Member) : Plan :=
  let offset := stem ++ "_offset"
  let head := stem ++ "_head"
  let memoryPointer := stem ++ "_memory"
  let next := stem ++ "_next"
  let prefixStmts : List Stmt :=
    [ .letVar offset (.mload base)
    , guard (.le (.localVar offset) (.literal (2^64-1)))
    , .letVar head (.add base (.localVar offset))
    , guard (.logicalNot (.slt (.sub dataEnd (.localVar head)) (.literal (32*schema.length)))) ] ++
    allocate memoryPointer next (.literal (32*schema.length))
  let members : List (List String × List Stmt) := schema.zipIdx.map fun (member, i) =>
    let destination := Expr.add (.localVar memoryPointer) (.literal (32*i))
    let memberStem := stem ++ "_array" ++ toString i
    match member with
    | .scalar field =>
        let value := Expr.mload (.add (.localVar head) (.literal (32*i)))
        ([], scalarChecks field.kind value ++ [.mstore destination value])
    | .scalarArray field =>
        (arrayNames memberStem,
          array (.localVar head) dataEnd i memberStem field.kind none ++
            [.mstore destination (.localVar (memberStem ++ "_memory"))])
    | .structArray _ fields =>
        (arrayNames memberStem,
          array (.localVar head) dataEnd i memberStem .bool (some (fields.map (·.kind))) ++
            [.mstore destination (.localVar (memberStem ++ "_memory"))])
    | .bytesField _ false =>
        let bytesStem := stem ++ "_bytes" ++ toString i
        (bytesNames bytesStem,
          bytesAt (.localVar head) (.add (.localVar head) (.literal (32*i))) dataEnd bytesStem ++
            [.mstore destination (.localVar (bytesStem ++ "_memory"))])
    | .dynStructArray _ _ elements =>
        (dynStructArrayNames memberStem elements,
          dynStructArray (.localVar head) dataEnd i memberStem elements ++
            [.mstore destination (.localVar (memberStem ++ "_memory"))])
    | .bytesField _ true | .nestedStruct _ _ _ _ _ | .bytesArray _ => ([], [])
  { memoryPointer
    names := [offset, head, memoryPointer, next] ++ members.flatMap (·.1)
    body := prefixStmts ++ members.flatMap (·.2) }

end Compiler.CompilationModel.SolidityImport.AbiMemoryDecode
