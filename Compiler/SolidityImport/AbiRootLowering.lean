import Compiler.SolidityImport.AbiSchema
import Compiler.SolidityImport.AbiLowering

namespace Compiler.CompilationModel.SolidityImport.AbiRootLowering
open AbiSchema AbiLowering

/-- Every generated name must be reserved by the importer before lowering the
source body. The schema was checked separately; no type coercion occurs here. -/
structure Plan where
  calldataPointer : String
  memoryPointer : String
  names : List String
  body : List Stmt
  deriving Inhabited

/-- Binding of the memory pointer of array member `i` materialized under `stem`. -/
def memberArrayMemoryPointer (stem : String) (i : Nat) : String :=
  stem ++ "_array" ++ toString i ++ "_memory"

/-- Materialize a schema-checked struct from a validated calldata pointer into
freshly allocated memory, returning the memory pointer, reserved binding names,
and statements. Matches solc's `convert_t_struct_calldata_ptr_to_t_struct_memory_ptr`.
With `wrapper := false` (the root argument tuple, see `rootArray`) no struct is
allocated, scalar members are skipped, and each array member stays in its own
pointer binding (`memberArrayMemoryPointer`): solc's `abi_decode_tuple`
allocates only the parameters themselves. -/
def materializeFromCalldata (calldataPointer stem : String)
    (schema : List Member) (fuel : Nat := 16) (wrapper : Bool := true) : Plan :=
  match fuel with
  | 0 => { calldataPointer, memoryPointer := stem ++ "_memory", names := [], body := [] }
  | fuel + 1 => Id.run do
    let memoryPointer := stem ++ "_memory"
    let nextPointer := stem ++ "_next"
    let mut names := if wrapper then [memoryPointer, nextPointer] else []
    let mut body : List Stmt := if !wrapper then [] else [
      .letVar memoryPointer (.mload (.literal 64)),
      .letVar nextPointer (.add (.localVar memoryPointer) (.literal (32*schema.length))),
      .ite (.le (.localVar nextPointer) (.literal (2^64-1))) [] [.panicCode (.literal 0x41)],
      .ite (.ge (.localVar nextPointer) (.localVar memoryPointer)) [] [.panicCode (.literal 0x41)],
      .mstore (.literal 64) (.localVar nextPointer)]
    for (member, i) in schema.zipIdx do
      let destination := Expr.add (.localVar memoryPointer) (.literal (32*i))
      let store := fun (value : Expr) => if wrapper then [Stmt.mstore destination value] else []
      match member with
      | .scalar field =>
        if !wrapper then continue
        let value := Expr.calldataload (.add (.localVar calldataPointer) (.literal (32*i)))
        let bound := SolidityAbi.scalarBound field.kind
        if bound < 2^256 then body := body ++ [guard (.lt value (.literal bound))]
        body := body ++ [.mstore destination value]
      | .bytesField _ _ =>
        let memberStem := stem ++ "_bytes" ++ toString i
        let bytesPointer := memberStem ++ "_memory"
        let header := memberStem ++ "_header"
        let length := memberStem ++ "_length"
        let data := memberStem ++ "_data"
        let next := memberStem ++ "_next"
        let copyIndex := memberStem ++ "_index"
        names := names ++ [bytesPointer, header, length, data, next, copyIndex]
        body := body ++
          memoryBytesField (.localVar calldataPointer) i
            bytesPointer header length data next copyIndex ++
          store (.localVar bytesPointer)
      | .scalarArray field =>
        let memberStem := stem ++ "_array" ++ toString i
        let arrayPointer := memberArrayMemoryPointer stem i
        let header := memberStem ++ "_header"
        let length := memberStem ++ "_length"
        let data := memberStem ++ "_data"
        let next := memberStem ++ "_next"
        let elementStem := memberStem ++ "_element"
        names := names ++ [arrayPointer, header, length, data, next, elementStem ++ "_index"]
        body := body ++ [.letVar arrayPointer (.mload (.literal 64))] ++
          memoryStaticArrayHead (.localVar calldataPointer) (.localVar arrayPointer) i 1
            header length data next ++
          materializeStaticScalarArray (.localVar data) (.localVar length)
            (.localVar arrayPointer) (.localVar next) elementStem field.kind ++
          store (.localVar arrayPointer)
      | .structArray _ fields =>
        let memberStem := stem ++ "_array" ++ toString i
        let arrayPointer := memberArrayMemoryPointer stem i
        let header := memberStem ++ "_header"
        let length := memberStem ++ "_length"
        let data := memberStem ++ "_data"
        let next := memberStem ++ "_next"
        let elementStem := memberStem ++ "_element"
        names := names ++ [arrayPointer, header, length, data, next,
          elementStem ++ "_index", elementStem ++ "_element",
          elementStem ++ "_next", elementStem ++ "_source"]
        body := body ++ [.letVar arrayPointer (.mload (.literal 64))] ++
          memoryStaticArrayHead (.localVar calldataPointer) (.localVar arrayPointer) i fields.length
            header length data next ++
          materializeStaticStructArray (.localVar data) (.localVar length)
            (.localVar arrayPointer) (.localVar next) elementStem (fields.map (·.kind)) ++
          store (.localVar arrayPointer)
      | .bytesArray _ =>
        -- `abi_decode_t_array$_t_bytes_memory_ptr_$dyn_memory_ptr`: the
        -- pointer array, then each element's eager `bytes` copy.
        let memberStem := stem ++ "_array" ++ toString i
        let arrayPointer := memberArrayMemoryPointer stem i
        let header := memberStem ++ "_header"
        let length := memberStem ++ "_length"
        let data := memberStem ++ "_data"
        let next := memberStem ++ "_next"
        let index := memberStem ++ "_index"
        let elementStem := memberStem ++ "_bytes"
        let element := elementStem ++ "_memory"
        let elementNames := [element, elementStem ++ "_header", elementStem ++ "_length",
          elementStem ++ "_data", elementStem ++ "_next", elementStem ++ "_index"]
        names := names ++ [arrayPointer, header, length, data, next, index] ++ elementNames
        let slot := Expr.add (.localVar data) (.mul (.localVar index) (.literal 32))
        body := body ++ [.letVar arrayPointer (.mload (.literal 64))] ++
          memoryStaticArrayHead (.localVar calldataPointer) (.localVar arrayPointer) i 1
            header length data next ++
          [.mstore (.localVar arrayPointer) (.localVar length),
           .mstore (.literal 64) (.localVar next),
           .forEach index (.localVar length) (
             memoryBytesAt (.localVar data) slot element (elementStem ++ "_header")
               (elementStem ++ "_length") (elementStem ++ "_data") (elementStem ++ "_next")
               (elementStem ++ "_index") ++
             [.mstore (.add (.add (.localVar arrayPointer) (.literal 32))
               (.mul (.localVar index) (.literal 32))) (.localVar element)])] ++
          store (.localVar arrayPointer)
      | .dynamicStructArray _ fields =>
        -- `abi_decode_t_array$_t_struct$_S_$dyn_memory_ptr`: the pointer
        -- array (one head word per element), then per element the offset
        -- bound, `abi_decode_t_struct$_S_$_memory_ptr` (head-size check, its
        -- allocation) and each field in order, `bytes` fields eagerly copied.
        let memberStem := stem ++ "_array" ++ toString i
        let arrayPointer := memberArrayMemoryPointer stem i
        let header := memberStem ++ "_header"
        let length := memberStem ++ "_length"
        let data := memberStem ++ "_data"
        let next := memberStem ++ "_next"
        let index := memberStem ++ "_index"
        let elementStem := memberStem ++ "_element"
        let source := elementStem ++ "_source"
        let element := elementStem ++ "_memory"
        let elementNext := elementStem ++ "_next"
        let headWords := fields.length
        let mut fieldNames : List String := []
        let mut fieldBody : List Stmt := []
        for (field, k) in fields.zipIdx do
          let destination := Expr.add (.localVar element) (.literal (32*k))
          match field with
          | .scalar f =>
            let value := Expr.calldataload (.add (.localVar source) (.literal (32*k)))
            let bound := SolidityAbi.scalarBound f.kind
            if bound < 2^256 then fieldBody := fieldBody ++ [guard (.lt value (.literal bound))]
            fieldBody := fieldBody ++ [.mstore destination value]
          | _ =>
            let fieldStem := elementStem ++ "_bytes" ++ toString k
            fieldNames := fieldNames ++ [fieldStem ++ "_memory", fieldStem ++ "_header",
              fieldStem ++ "_length", fieldStem ++ "_data", fieldStem ++ "_next", fieldStem ++ "_index"]
            fieldBody := fieldBody ++
              memoryBytesField (.localVar source) k (fieldStem ++ "_memory") (fieldStem ++ "_header")
                (fieldStem ++ "_length") (fieldStem ++ "_data") (fieldStem ++ "_next")
                (fieldStem ++ "_index") ++
              [.mstore destination (.localVar (fieldStem ++ "_memory"))]
        names := names ++ [arrayPointer, header, length, data, next, index, source, element,
          elementNext] ++ fieldNames
        let slot := Expr.add (.localVar data) (.mul (.localVar index) (.literal 32))
        let relative := Expr.calldataload slot
        let allocationGuard := fun condition =>
          Stmt.ite condition [] [.panicCode (.literal 0x41)]
        body := body ++ [.letVar arrayPointer (.mload (.literal 64))] ++
          memoryStaticArrayHead (.localVar calldataPointer) (.localVar arrayPointer) i 1
            header length data next ++
          [.mstore (.localVar arrayPointer) (.localVar length),
           .mstore (.literal 64) (.localVar next),
           .forEach index (.localVar length) (
             [guard (.le relative (.literal (2^64-1))),
              .letVar source (.add (.localVar data) relative),
              guard (.logicalNot (.slt (.sub .calldatasize (.localVar source))
                (.literal (32*headWords)))),
              .letVar element (.mload (.literal 64)),
              .letVar elementNext (.add (.localVar element) (.literal (32*headWords))),
              allocationGuard (.le (.localVar elementNext) (.literal (2^64-1))),
              allocationGuard (.ge (.localVar elementNext) (.localVar element)),
              .mstore (.literal 64) (.localVar elementNext)] ++
             fieldBody ++
             [.mstore (.add (.add (.localVar arrayPointer) (.literal 32))
               (.mul (.localVar index) (.literal 32))) (.localVar element)])] ++
          store (.localVar arrayPointer)
      | .nestedStruct _ _ _ _ subSchema =>
        let memberStem := stem ++ "_struct" ++ toString i
        let subCalldata := memberStem ++ "_calldata"
        let subMat := materializeFromCalldata subCalldata memberStem subSchema fuel
        names := names ++ [subCalldata] ++ subMat.names
        body := body ++
          memoryNestedStructHead (.localVar calldataPointer) i subSchema.length subCalldata ++
          subMat.body ++
          store (.localVar subMat.memoryPointer)
    return { calldataPointer, memoryPointer, names, body }

/-- Materialize a single flat static struct element from a calldata pointer
expression into freshly allocated memory, returning the memory pointer,
reserved binding names, and statements. -/
def materializeElementFromCalldata (source : Expr) (stem : String)
    (fields : List ScalarField) : String × List String × List Stmt := Id.run do
  let sourceBinding := stem ++ "_source"
  let memoryPointer := stem ++ "_memory"
  let nextPointer := stem ++ "_next"
  let names := [sourceBinding, memoryPointer, nextPointer]
  let mut body : List Stmt := [
    .letVar sourceBinding source,
    guard (.logicalNot (.slt (.sub .calldatasize (.localVar sourceBinding))
      (.literal (32*fields.length)))),
    .letVar memoryPointer (.mload (.literal 64)),
    .letVar nextPointer (.add (.localVar memoryPointer) (.literal (32*fields.length))),
    .ite (.le (.localVar nextPointer) (.literal (2^64-1))) [] [.panicCode (.literal 0x41)],
    .ite (.ge (.localVar nextPointer) (.localVar memoryPointer)) [] [.panicCode (.literal 0x41)],
    .mstore (.literal 64) (.localVar nextPointer)]
  for (field, i) in fields.zipIdx do
    let value := Expr.calldataload (.add (.localVar sourceBinding) (.literal (32*i)))
    let bound := SolidityAbi.scalarBound field.kind
    if bound < 2^256 then body := body ++ [guard (.lt value (.literal bound))]
    body := body ++ [.mstore (.add (.localVar memoryPointer) (.literal (32*i))) value]
  return (memoryPointer, names, body)

/-- Build the entry decoder in declaration order. Memory allocation begins at
the current free pointer, initialized once by the function prelude. Calldata
only validates the root head here; field checks remain at the actual reads.
A struct with only static members is encoded in place in the root head, from
word `parameterHeadWord`; any other struct through an offset at that word. -/
def root (stem : String) (rootHeadWords parameterHeadWord : Nat)
    (schema : List Member) (inMemory : Bool) : Plan := Id.run do
  let calldataPointer := stem ++ "_calldata"
  let memoryPointer := stem ++ "_memory"
  let names := [calldataPointer]
  let body :=
    if schema.any isDynamicMember then
      tupleHead calldataPointer rootHeadWords parameterHeadWord schema.length
    else
      [guard (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal (32*rootHeadWords)))),
       .letVar calldataPointer (.literal (4 + 32*parameterHeadWord))]
  if !inMemory then return { calldataPointer, memoryPointer, names, body }
  let mat := materializeFromCalldata calldataPointer stem schema
  return {
    calldataPointer
    memoryPointer := mat.memoryPointer
    names := names ++ mat.names
    body := body ++ mat.body
  }

/-- Unread head word standing for a root parameter before a `rootArray` view. -/
def rootArrayPlaceholder : Member := .scalar ⟨"", .uint ⟨31, by decide⟩⟩

/-- `w` placeholders, then `member`: the root argument tuple seen as a struct
whose word `w` is the root array parameter `member`. -/
def rootArraySchema (word : Nat) (member : Member) : List Member :=
  List.replicate word rootArrayPlaceholder ++ [member]

/-- Entry decoder of a root `S[]` parameter viewed as the last member of
`schema` (see `rootArraySchema`) in the root argument tuple, whose pointer is
4 and against which ABI offsets are relative. solc decodes root arrays
eagerly: calldata gets the full array-head checks of `abi_decode_t_array_*_calldata_ptr`
at entry (element reads re-check lazily), memory the same eager copy as a
struct-array member (`memoryStaticArrayHead` + `materializeStaticStructArray`),
and allocates nothing else (no struct for the root tuple): the array pointer
stays in `memberArrayMemoryPointer stem w` (read by `MemParam.memoryMemberWord`). -/
def rootArray (stem : String) (rootHeadWords : Nat) (schema : List Member)
    (inMemory : Bool) : Plan :=
  let calldataPointer := stem ++ "_calldata"
  let tuple := Stmt.letVar calldataPointer (.literal 4)
  if inMemory then
    let mat := materializeFromCalldata calldataPointer stem schema (wrapper := false)
    { calldataPointer
      memoryPointer := memberArrayMemoryPointer stem (schema.length - 1)
      names := calldataPointer :: mat.names
      body := [guard (.logicalNot (.slt (.sub .calldatasize (.literal 4))
          (.literal (32*rootHeadWords)))), tuple] ++ mat.body }
  else
    let word := schema.length - 1
    let elementWords := match schema.getLast? with
      | some (.structArray _ fields) => fields.length
      | _ => 1
    let offset := stem ++ "_offset"
    let header := stem ++ "_header"
    let length := stem ++ "_length"
    let data := stem ++ "_data"
    { calldataPointer
      memoryPointer := stem ++ "_memory"
      names := [calldataPointer, offset, header, length, data]
      body := scalarArrayCalldataHead offset header length data rootHeadWords (4 + 32*word)
          elementWords ++ [tuple] }

/-- Scalar field reads preserve the eager-memory/lazy-calldata distinction.
The importer must first resolve a scalar member, rather than treating an array
pointer as a scalar. No fallback for an unsupported member is provided. -/
def scalarRead (plan : Plan) (inMemory : Bool) (index : Nat)
    (kind : SolidityAbi.ScalarKind) : List Stmt × Expr :=
  if inMemory then ([], .mload (.add (.localVar plan.memoryPointer) (.literal (32*index))))
  else
    let value := Expr.calldataload (.add (.localVar plan.calldataPointer) (.literal (32*index)))
    let bound := SolidityAbi.scalarBound kind
    (if bound < 2^256 then [guard (.lt value (.literal bound))] else [], value)

end Compiler.CompilationModel.SolidityImport.AbiRootLowering
