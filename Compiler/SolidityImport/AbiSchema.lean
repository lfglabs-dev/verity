import Lean
import Compiler.SolidityImport.SolidityAbi
import Compiler.CompilationModel.AbiTypeLayout

namespace Compiler.CompilationModel.SolidityImport.AbiSchema
open Lean

/-- Keep the exact offending solc node so the importer can use its `src` span
with the existing file:line:column reporter. Schema failure is never calldata
malformation and must never become an EVM runtime revert. -/
structure Failure where
  node : Json
  message : String

structure ScalarField where
  name : String
  kind : SolidityAbi.ScalarKind
  deriving Repr

inductive Member where
  | scalar (field : ScalarField)
  /-- A `bytes` or `string` member: both share the dynamic byte-array ABI
  encoding; `isString` only selects the ABI type name (`string` vs `bytes`). -/
  | bytesField (name : String) (isString : Bool := false)
  | scalarArray (field : ScalarField)
  | structArray (name : String) (fields : List ScalarField)
  | nestedStruct (name : String) (structId : Nat) (structName : String) (members : List (String × String)) (schema : List Member)
  /-- A dynamic array of `bytes` (`bytes[]`); only produced for root parameters. -/
  | bytesArray (name : String)
  /-- A dynamic array of dynamic flat structs (`S[]` where `S` has a `bytes` or
  `string` field): every field is a `scalar` or a `bytesField`. The ABI layout
  has one head offset per element, relative to the array data, and a tail per
  element. Produced for root parameters and for members of a struct
  (`structArrayMember` with `dynamicFields := true`); the member of a struct
  has `bytes` fields only. -/
  | dynamicStructArray (name : String) (fields : List Member)
  deriving Repr

def isDynamicMember : Member → Bool
  | .scalar _ => false
  | .bytesField _ _ | .scalarArray _ | .structArray _ _ | .nestedStruct _ _ _ _ _
  | .bytesArray _ | .dynamicStructArray _ _ => true

/-- Whether a schema has a `dynamicStructArray` member, directly or in a nested struct. For
the schema of a struct that is an array of structs with `bytes` fields as a member of that
struct; the schema of a root `S[]` parameter (the root tuple of that one array) has one too. -/
partial def hasDynamicStructArrayMember : List Member → Bool
  | [] => false
  | .dynamicStructArray _ _ :: _ => true
  | .nestedStruct _ _ _ _ sub :: rest =>
      hasDynamicStructArrayMember sub || hasDynamicStructArrayMember rest
  | _ :: rest => hasDynamicStructArrayMember rest

private def fail (node : Json) (message : String) : Except Failure α :=
  .error ⟨node, message⟩

private def field (node : Json) (key : String) : Except Failure Json :=
  (node.getObjVal? key).mapError fun _ => ⟨node, s!"ABI schema: missing {key}"⟩

private def stringField (node : Json) (key : String) : Except Failure String := do
  let value ← field node key
  value.getStr?.mapError fun _ => ⟨node, s!"ABI schema: {key} must be a string"⟩

private def members (node : Json) : Except Failure (List Json) := do
  unless (← stringField node "nodeType") == "StructDefinition" do
    fail node "ABI schema: expected a struct declaration"
  let value ← field node "members"
  let items ← value.getArr?.mapError fun _ => ⟨node, "ABI schema: invalid members"⟩
  if items.isEmpty then fail node "ABI schema: empty structs are unsupported"
  else pure items.toList

/-- The diagnostic for a user-defined type name `ty` that does not resolve to a struct
declaration: it names the field's actual type (an `enum`, a user-defined value type or a
contract type, from solc's type descriptions) rather than reporting an unresolved struct.
Such fields need their own ABI semantics (an enum's range check, a value type's underlying
type) before admission. -/
def unsupportedUserTypeMessage (ty : Json) (id : Nat) : String :=
  let descriptions := (ty.getObjVal? "typeDescriptions").toOption
  let typeString := descriptions.bind fun d => (d.getObjVal? "typeString").toOption.bind
    (·.getStr?.toOption)
  let typeIdentifier := descriptions.bind fun d => (d.getObjVal? "typeIdentifier").toOption.bind
    (·.getStr?.toOption)
  match typeString, typeIdentifier with
  | some name, some ident =>
      if ident.startsWith "t_enum$" then s!"ABI schema: unsupported struct field type {name}"
      else if ident.startsWith "t_userDefinedValueType$" then
        s!"ABI schema: unsupported struct field type {name} (user-defined value type)"
      else if ident.startsWith "t_contract$" then
        s!"ABI schema: unsupported struct field type {name}"
      else s!"ABI schema: unresolved struct declaration {id}"
  | _, _ => s!"ABI schema: unresolved struct declaration {id}"

/-- The diagnostic for a non-user-defined struct field type outside this slice
(e.g. a `function` pointer or `mapping`): names the field's actual Solidity type
from `typeDescriptions.typeString`. -/
def unsupportedFieldTypeMessage (ty : Json) : String :=
  let typeString := (ty.getObjVal? "typeDescriptions").toOption.bind fun d =>
    (d.getObjVal? "typeString").toOption.bind (·.getStr?.toOption)
  match typeString with
  | some name => s!"ABI schema: unsupported struct field type {name}"
  | none => "ABI schema: expected an unsigned scalar type"

private def isContractTypeName (node : Json) : Bool :=
  match node.getObjVal? "typeDescriptions" with
  | .ok td =>
      match td.getObjVal? "typeString" with
      | .ok (.str s) => s.startsWith "contract "
      | _ => false
  | _ => false

private def isUdvtTypeName (node : Json) (resolveUdvt : Nat → Option String) : Bool :=
  match node.getObjVal? "referencedDeclaration" with
  | .ok ref =>
      match ref.getNat? with
      | .ok id => (resolveUdvt id).isSome
      | _ => false
  | _ => false

/-- Parse a Solidity elementary scalar type name (`address`, `bool`, `bytes1`..`bytes32`,
`uint8`..`uint256`, `int8`..`int256`) with no fallback or coercion. Used for both direct
elementary fields and the underlying type of a user-defined value type. -/
def elementaryScalarKind (node : Json) (name : String) :
    Except Failure SolidityAbi.ScalarKind := do
  if name == "address" || name == "address payable" then return .address
  if name == "bool" then return .bool
  if name == "bytes32" then return .bytes32
  if name.startsWith "bytes" then
    if let some w := (name.drop 5).toString.toNat? then
      if 1 ≤ w && w < 32 then
        if hw : w - 1 < 31 then return .fixedBytes ⟨w - 1, hw⟩
        else fail node s!"ABI schema: invalid fixed bytes width {w}"
  if name == "int" || name.startsWith "int" then
    let width := if name == "int" then some 256 else (name.drop 3).toString.toNat?
    if let some width := width then
      if 8 ≤ width ∧ width ≤ 256 ∧ width % 8 = 0 then
        let bytes := width / 8 - 1
        if hb : bytes < 32 then return .int ⟨bytes, hb⟩
        else fail node "ABI schema: signed width outside [8,256]"
      else fail node s!"ABI schema: invalid signed width {width}"
  let width := if name == "uint" then some 256 else
    if name.startsWith "uint" then (name.drop 4).toString.toNat? else none
  let some width := width | fail node s!"ABI schema: unsupported scalar {name}"
  if 8 ≤ width ∧ width ≤ 256 ∧ width % 8 = 0 then
    let bytes := width / 8 - 1
    if hb : bytes < 32 then return .uint ⟨bytes, hb⟩
    else fail node "ABI schema: unsigned width outside [8,256]"
  else fail node s!"ABI schema: invalid unsigned width {width}"

/-- Parse only supported scalar, enum, or user-defined value type syntax, with no
fallback or coercion. Interface and contract types (`UserDefinedTypeName` with
`contract ...` type string) have the exact Solidity ABI encoding and 160-bit
validation of `address`. User-defined value types delegate to their underlying
elementary scalar type. -/
def scalarKind (node : Json) (resolveEnum : Nat → Option Nat := fun _ => none)
    (resolveUdvt : Nat → Option String := fun _ => none) :
    Except Failure SolidityAbi.ScalarKind := do
  let kind ← stringField node "nodeType"
  if kind == "UserDefinedTypeName" then
    if isContractTypeName node then
      return .address
    if let .ok ref := node.getObjVal? "referencedDeclaration" then
      if let .ok id := ref.getNat? then
        if let some count := resolveEnum id then
          if count > 0 && count ≤ 256 then
            return .enum count
          else
            fail node s!"ABI schema: invalid enum member count {count}"
        if let some underlying := resolveUdvt id then
          return ← elementaryScalarKind node underlying
  unless kind == "ElementaryTypeName" do
    fail node "ABI schema: expected an unsigned scalar type"
  elementaryScalarKind node (← stringField node "name")

def scalarField (node : Json) (resolveEnum : Nat → Option Nat := fun _ => none)
    (resolveUdvt : Nat → Option String := fun _ => none) :
    Except Failure ScalarField := do
  return { name := ← stringField node "name",
           kind := ← scalarKind (← field node "typeName") resolveEnum resolveUdvt }

/-- A struct member declared `bytes` or `string` (an elementary type name). -/
private def isBytesFieldDecl (member : Json) : Bool :=
  match member.getObjVal? "typeName" with
  | .ok ty =>
      (ty.getObjVal? "nodeType" |>.toOption.bind (·.getStr?.toOption)) == some "ElementaryTypeName" &&
        match ty.getObjVal? "name" |>.toOption.bind (·.getStr?.toOption) with
        | some n => n == "bytes" || n == "string"
        | none => false
  | .error _ => false

/-- The `structArray` member `name` for the dynamic array type node `ty` of a
flat scalar struct (`S[]`): a struct-array member or a root `S[]` parameter.
Resolves the declaration id, never the textual struct name. With
`dynamicFields` (root parameters only), a struct with a `bytes` or `string`
field gives a `dynamicStructArray`; its other fields stay unsigned scalars. -/
def structArrayMember (resolve : Nat → Option Json) (name : String) (ty : Json)
    (resolveEnum : Nat → Option Nat := fun _ => none) (dynamicFields : Bool := false)
    (resolveUdvt : Nat → Option String := fun _ => none) :
    Except Failure Member := do
  unless (← stringField ty "nodeType") == "ArrayTypeName" do
    fail ty "ABI schema: expected a dynamic array type"
  -- solc omits `length` for dynamic arrays (some AST producers use null).
  if let .ok length := ty.getObjVal? "length" then
    unless length.isNull do fail ty "ABI schema: fixed arrays are unsupported"
  let base ← field ty "baseType"
  unless (← stringField base "nodeType") == "UserDefinedTypeName" do
    fail base "ABI schema: expected a flat struct array element"
  let ref ← field base "referencedDeclaration"
  let id ← ref.getNat?.mapError fun _ => ⟨base, "ABI schema: invalid struct declaration id"⟩
  let some decl := resolve id | fail base (unsupportedUserTypeMessage base id)
  let items ← members decl
  if dynamicFields && items.any isBytesFieldDecl then
    let fields ← items.mapM fun item => do
      if isBytesFieldDecl item then
        let fty ← field item "typeName"
        return .bytesField (← stringField item "name") ((← stringField fty "name") == "string")
      else return .scalar (← scalarField item resolveEnum resolveUdvt)
    return .dynamicStructArray name fields
  let fields ← items.mapM (scalarField · resolveEnum resolveUdvt)
  return .structArray name fields

/-- Schema for Market- and Offer-shaped roots: scalars (including signed integers,
fixed bytes, enums, and user-defined value types), dynamic bytes/strings,
nested dynamic structs, and dynamic arrays of scalars or flat scalar structs.
Resolves declaration ids, never textual struct names. -/
def root (resolve : Nat → Option Json) (node : Json) (seen : List Nat := [])
    (fuel : Nat := 16) (resolveEnum : Nat → Option Nat := fun _ => none)
    (resolveUdvt : Nat → Option String := fun _ => none) :
    Except Failure (List Member) :=
  match fuel with
  | 0 => fail node "ABI schema: struct nesting depth exceeded"
  | fuel + 1 => do
    (← members node).mapM fun member => do
      let mname ← stringField member "name"
      let ty ← field member "typeName"
      let tyKind ← stringField ty "nodeType"
      if tyKind == "ElementaryTypeName" then
        let elementary ← stringField ty "name"
        if elementary == "bytes" || elementary == "string" then
          return .bytesField mname (elementary == "string")
        else
          return .scalar (← scalarField member resolveEnum resolveUdvt)
      if tyKind == "UserDefinedTypeName" then
        if isContractTypeName ty then
          return .scalar { name := mname, kind := .address }
        let ref ← field ty "referencedDeclaration"
        let id ← ref.getNat?.mapError fun _ => ⟨ty, "ABI schema: invalid struct declaration id"⟩
        if let some variantCount := resolveEnum id then
          if 0 < variantCount ∧ variantCount ≤ 256 then
            return .scalar { name := mname, kind := .enum variantCount }
          else
            fail ty s!"ABI schema: invalid enum member count {variantCount}"
        if let some underlying := resolveUdvt id then
          return .scalar { name := mname, kind := ← elementaryScalarKind ty underlying }
        if seen.contains id then
          fail ty "ABI schema: recursive struct declaration"
        let some decl := resolve id | fail ty (unsupportedUserTypeMessage ty id)
        unless (← stringField decl "nodeType") == "StructDefinition" do
          fail ty (unsupportedFieldTypeMessage ty)
        let sname ← stringField decl "name"
        let subMembers ← (← members decl).mapM fun sub => do
          let subName ← stringField sub "name"
          let subTyDesc ← field sub "typeDescriptions"
          let subTyStr ← stringField subTyDesc "typeString"
          return (subName, subTyStr)
        let subSchema ← root resolve decl (id :: seen) fuel resolveEnum resolveUdvt
        unless subSchema.any isDynamicMember do
          fail ty "ABI schema: static nested structs inside dynamic structs are outside this slice"
        return .nestedStruct mname id sname subMembers subSchema
      if tyKind != "ArrayTypeName" then
        fail ty (unsupportedFieldTypeMessage ty)
      -- solc omits `length` for dynamic arrays (some AST producers use null).
      if let .ok length := ty.getObjVal? "length" then
        unless length.isNull do fail ty "ABI schema: fixed arrays are unsupported"
      let base ← field ty "baseType"
      if (← stringField base "nodeType") == "ElementaryTypeName" ||
          ((← stringField base "nodeType") == "UserDefinedTypeName" &&
            (isContractTypeName base || isUdvtTypeName base resolveUdvt)) then
        return .scalarArray { name := mname, kind := ← scalarKind base resolveEnum resolveUdvt }
      let element ← structArrayMember resolve mname ty resolveEnum (dynamicFields := true)
        (resolveUdvt := resolveUdvt)
      -- A struct member that is an array of structs with `bytes` fields; `string` fields of its
      -- elements (same ABI encoding, other diagnostics and readers) stay outside this slice.
      if let .dynamicStructArray _ fields := element then
        if fields.any (fun f => match f with | .bytesField _ true => true | _ => false) then
          fail ty "ABI schema: string fields in arrays of structs inside a struct are unsupported"
      return element

def scalarType : SolidityAbi.ScalarKind → ParamType
  | .uint width => if width.val == 31 then .uint256 else .uintN (8*(width.val+1))
  | .int width => if width.val == 31 then .int256 else .intN (8*(width.val+1))
  | .address => .address
  | .bool => .bool
  | .bytes32 => .bytes32
  | .fixedBytes width => .bytesN (width.val + 1)
  | .enum _ => .uintN 8

mutual
  def memberType : Member → ParamType
    | .scalar field => scalarType field.kind
    | .bytesField _ isString => if isString then .string else .bytes
    | .scalarArray field => .array (scalarType field.kind)
    | .structArray _ fields => .array (.tuple (fields.map fun f => scalarType f.kind))
    | .nestedStruct _ _ _ _ subSchema => .tuple (memberTypeList subSchema)
    | .bytesArray _ => .array .bytes
    | .dynamicStructArray _ fields => .array (.tuple (memberTypeList fields))
  termination_by m => sizeOf m

  def memberTypeList : List Member → List ParamType
    | [] => []
    | m :: rest => memberType m :: memberTypeList rest
  termination_by ms => sizeOf ms
end

def paramType (schema : List Member) : ParamType := .tuple (memberTypeList schema)

mutual
  /-- Whether a member is, or (through nested structs) contains, a `string`. -/
  def memberHasString : Member → Bool
    | .bytesField _ isString => isString
    | .nestedStruct _ _ _ _ subSchema => membersHaveString subSchema
    | .dynamicStructArray _ fields => membersHaveString fields
    | _ => false
  termination_by m => sizeOf m

  def membersHaveString : List Member → Bool
    | [] => false
    | m :: rest => memberHasString m || membersHaveString rest
  termination_by ms => sizeOf ms
end

mutual
  /-- Whether a member is, or (through nested structs) contains, an `enum`. -/
  def memberHasEnum : Member → Bool
    | .scalar field => match field.kind with | .enum _ => true | _ => false
    | .scalarArray field => match field.kind with | .enum _ => true | _ => false
    | .structArray _ fields => fields.any fun f => match f.kind with | .enum _ => true | _ => false
    | .nestedStruct _ _ _ _ subSchema => membersHaveEnum subSchema
    | .dynamicStructArray _ fields => membersHaveEnum fields
    | .bytesField _ _ | .bytesArray _ => false
  termination_by m => sizeOf m

  def membersHaveEnum : List Member → Bool
    | [] => false
    | m :: rest => memberHasEnum m || membersHaveEnum rest
  termination_by ms => sizeOf ms
end

end Compiler.CompilationModel.SolidityImport.AbiSchema
