import Lean
import Compiler.SolidityImport.ExprHelpers

open Lean Meta Elab Command

namespace Compiler.CompilationModel.SolidityImport

/-!
# Solidity Import Storage & Struct Layout Helpers

Extracted storage-path qualification, struct layout decoding, dynamic storage array
slot arithmetic, and struct mapping slot helpers for the Solidity frontend importer,
accompanied by a 3-layer `StorageLayoutMetaSpec` specification bundle.
-/

def rawStorageFieldName : String := "_verity_raw_storage"

/-- Storage bytes of a value-type element of a packed static storage array: `uintN` /
`intN` take `N / 8`, `bytesN` takes `N`, `address` / contract types `20`, `bool` and
enums `1`. `none` for every other type. -/
def storageValueTypeBytes? (ty : String) : Option Nat :=
  if ty == "bool" || ty.startsWith "enum " then some 1
  else if ty == "address" || ty == "address payable" || ty.startsWith "contract " then some 20
  else if ty.startsWith "uint" then
    (bitsOf ty).bind fun w => if 0 < w && w ≤ 256 && w % 8 == 0 then some (w / 8) else none
  else if let some w := signedBitsOf ty then some (w / 8)
  else fixedBytesWidth? ty

/-- Storage slots of a static storage array type `T[N]`, `T[N][M]`, ... (outermost
dimension static), following solc's layout rules: a static array starts a fresh slot
and the next member starts a fresh slot after it; `N` value-type elements of `b` bytes
pack `32 / b` per slot (`ceil(N / (32 / b))` slots); each element of any other type
takes whole slots (`N * words`), where a dynamic inner dimension `T[]` takes one slot
and `baseWords?` sizes a non-value element type `T` (a storage struct). `none` when the
element type is unsized or a dimension is not a positive literal. -/
def staticArrayStorageWords? (ty : String) (baseWords? : Option Nat) : Option Nat := do
  let parts := ty.splitOn "["
  let base ← parts.head?
  let dims ← parts.tail.mapM fun dim =>
    if dim.endsWith "]" then some (dim.dropEnd 1).toString else none
  guard (!dims.isEmpty && dims.getLast? != some "")
  -- The current element type: its slot count, or its byte size when it is a packable value type.
  let init : Nat × Option Nat ← match storageValueTypeBytes? base, baseWords? with
    | some bytes, _ => some (0, some bytes)
    | none, some words => some (words, none)
    | none, none => none
  let (words, _) ← dims.foldlM (init := init) fun (words, packed?) dim => do
    if dim == "" then return (1, none)
    let n ← dim.toNat?
    guard (n > 0)
    match packed? with
    | some bytes =>
        let perSlot := 32 / bytes
        return ((n + perSlot - 1) / perSlot, none)
    | none => return (n * words, none)
  return words

/-- Element type and dimensions, innermost first, of a type name: its `ArrayTypeName` chain.
solc writes a length as an expression and its value only as the last dimension of the type it
prints for that node, so each node gives its own dimension; `none` is a dynamic one. -/
partial def arrayTypeShape (typeNode : Json) (dims : List (Option Nat) := []) :
    M (Json × List (Option Nat)) := do
  if optStr typeNode "nodeType" != some "ArrayTypeName" then return (typeNode, dims)
  let printed ← liftM (typeString typeNode)
  let some last := (printed.splitOn "[").getLast?
    | failAt typeNode s!"unsupported array type {printed}"
  let dim := (last.dropEnd 1).toString
  let hasLength := (field? typeNode "length").any (!·.isNull)
  unless last.endsWith "]" && (if hasLength then dim.toNat?.isSome else dim == "") do
    failAt typeNode s!"unsupported array type {printed}"
  arrayTypeShape (← mField typeNode "baseType") (dim.toNat? :: dims)

def topStructMemberFieldName (field member : String) : String :=
  let cleanMember := String.intercalate "__" (member.splitOn ".")
  s!"_verity_struct_{field}_{cleanMember}"

def splitSPathField (raw : String) : String × String :=
  match raw.splitOn "::" with
  | [f, p] => (f, p)
  | _ => (raw, "")

def qualifySPathMember (subPrefix member : String) : String :=
  if subPrefix == "" then member else s!"{subPrefix}.{member}"

def appendSPathSub (path : SPath) (subMember : String) : SPath :=
  let ext (raw : String) : String :=
    let (f, p) := splitSPathField raw
    let p' := qualifySPathMember p subMember
    s!"{f}::{p'}"
  match path with
  | .zero raw => .zero (ext raw)
  | .one raw k1 => .one (ext raw) k1
  | .two raw k1 k2 => .two (ext raw) k1 k2
  | other => other

def markField (name : String) : M Unit := do
  let env ← get
  unless env.referenced.contains name do
    modify fun e => { e with referenced := e.referenced.push name }

def markStructFixedArray (fieldName memberName : String) : M Unit := do
  let env ← get
  unless env.usedStructFixedArrays.contains (fieldName, memberName) do
    modify fun e => { e with usedStructFixedArrays := e.usedStructFixedArrays.push (fieldName, memberName) }

def markStructMapping (fieldName memberName : String) : M Unit := do
  let env ← get
  unless env.usedStructMappings.contains (fieldName, memberName) do
    modify fun e => { e with usedStructMappings := e.usedStructMappings.push (fieldName, memberName) }
  modify fun e => { e with usedRawStorage := true }

def markStructDynamicArray (fieldName memberName : String) : M Unit := do
  let env ← get
  unless env.usedStructDynamicArrays.contains (fieldName, memberName) do
    modify fun e => { e with usedStructDynamicArrays := e.usedStructDynamicArrays.push (fieldName, memberName) }
  modify fun e => { e with usedRawStorage := true }

def dynamicStorageArrayElement? (elemType : String) :
    Option (String × ParamType × SolidityAbi.ScalarKind) :=
  if elemType == "bytes4" then none else scalarArrayElement? (elemType ++ "[]")

def dynamicStorageArrayElemLayout (elemTy : String) : (Nat × Nat × Bool) :=
  if elemTy == "bool" then (8, 32, true)
  else if elemTy == "int256" || elemTy == "int" || elemTy == "bytes32" then (256, 1, false)
  else if elemTy == "address" || elemTy == "address payable" || elemTy.startsWith "contract " then (160, 1, false)
  else
    let bits := (bitsOf elemTy).getD 256
    let byteWidth := max 1 (bits / 8)
    (bits, max 1 (32 / byteWidth), false)

def resolveStructIdFromSolcType? (env : Env) (solcType : String) : Option Nat :=
  if solcType.startsWith "t_struct(" then
    let parts := solcType.splitOn ")"
    parts.getLast?.bind (fun s => (s.splitOn "_").head?.bind String.toNat?) |>.filter env.structs.contains
  else
    none

def normalizeSolcLayoutType (env : Env) (solcType : String) : String :=
  if solcType.startsWith "t_userDefinedValueType(" then
    let parts := solcType.splitOn ")"
    let byId? := parts.getLast?.bind String.toNat? |>.bind env.userValueTypeById.find?
    let innerName := ((solcType.drop 23).toString.splitOn ")").headD ""
    let byName? := env.userValueTypes.find? innerName
    match byId? <|> byName? with
    | some u => "t_" ++ u
    | none => solcType
  else
    solcType

def mappingKey (ty : String) : MetaM MappingKeyType :=
  match ty with
  | "t_bytes32" | "t_bytes4" => pure .bytes32
  | "t_address" | "t_address_payable" => pure .address
  | "t_uint256" | "t_int256" | "t_bool" => pure .uint256
  | _ =>
      if ty.startsWith "t_contract(" then pure .address
      else if ty.startsWith "t_enum(" then pure .uint256
      else if ty.startsWith "t_uint" || ty.startsWith "t_int" then do
        let numStr := if ty.startsWith "t_uint" then ty.drop 6 else ty.drop 5
        let some bits := numStr.toNat? | throwError "unsupported mapping key {ty}"
        unless bits > 0 && bits ≤ 256 && bits % 8 == 0 do
          throwError "unsupported mapping key {ty}"
        pure .uint256
      else throwError "unsupported mapping key {ty}"

def layoutType (types : Json) (id : String) : MetaM Json :=
  field types id

/-- Solidity names of the mapping keys of the state variable `name`
(`mapping(bytes32 id => ...)`), outermost first; `""` when unnamed. -/
def mappingKeyNames (env : Env) (name : String) : List String :=
  let decl := env.stateVars.toList.find? fun (_, j) => optStr j "name" == some name
  let rec go (fuel : Nat) (ty : Json) : List String :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if optStr ty "nodeType" == some "Mapping" then
        (optStr ty "keyName" |>.getD "") :: (match field? ty "valueType" with
          | some v => go fuel v
          | none => [])
      else []
  match decl.bind (fun (_, j) => field? j "typeName") with
  | some ty => go 8 ty
  | none => []

/-- Storage bytes of a function-typed member or array element: an external function is an
address and a selector (24 bytes), an internal one a code pointer (8 bytes). -/
def functionTypeBytes? (typeNode : Json) : Option Nat :=
  if optStr typeNode "nodeType" != some "FunctionTypeName" then none
  else if optStr typeNode "visibility" == some "external" then some 24
  else some 8

/-- Resolve the storage members of a struct. A mapping, array or function member whose type is
outside this slice does not reject the struct: it keeps the slots solc gives it and is recorded as
opaque, or as a length-only array, so that its own uses and every whole-struct operation reject.
The struct does reject when the size of a member is unknown: a value type this slice does not
know (`fixed`, `ufixed`), alone, in a fixed-size array or in a struct stored in place. Solidity allows
a struct to reach itself through a mapping or a dynamic array; `resolving` holds the structs
whose members are being resolved, so that such a struct ends in an opaque or length-only member
instead of an endless resolution. -/
partial def resolveRawStructInfo (structId : Nat) (at_ : Json) (resolving : List Nat := []) :
    M RawStructInfo := do
  let some sDecl := (← get).structs.find? structId
    | failAt at_ "unknown struct declaration"
  let sName ← mStr (← mField sDecl "name")
  if resolving.contains structId then
    failAt at_ s!"recursive storage struct {sName} is outside this slice"
  let resolving := structId :: resolving
  let sMembers ← mArr (← mField sDecl "members")
  unless !sMembers.isEmpty do
    failAt sDecl s!"empty storage struct {sName} is unsupported"
  let mut currWord : Nat := 0
  let mut currByte : Nat := 0
  let mut scalars : Array RawStructMemberInfo := #[]
  let mut mappings : Array StructMappingInfo := #[]
  let mut dynamicArrays : Array StructDynamicArrayInfo := #[]
  let mut subStructs : Array RawStructSubStructInfo := #[]
  let mut bytesMembers : Array RawStructBytesMemberInfo := #[]
  let mut opaqueMemberNames : Array String := #[]
  let mut opaqueMemberTypes : Array (String × String) := #[]
  let mut fixedArrays : Array StructFixedArrayInfo := #[]
  for mNode in sMembers do
    let mName ← mStr (← mField mNode "name")
    let mTy ← mType mNode
    let mTyNode ← mField mNode "typeName"
    if optStr mTyNode "nodeType" == some "Mapping" then
      let kNode ← mField mTyNode "keyType"
      let vNode ← mField mTyNode "valueType"
      let kTy ← mType kNode
      let vTy ← mType vNode
      let keyOf (ty : String) : Option MappingKeyType :=
        if ty == "address" || ty == "address payable" || ty.startsWith "contract " then
          some MappingKeyType.address
        else if ty == "uint256" || ty == "uint" || ty == "bool" || (bitsOf ty).isSome || (signedBitsOf ty).isSome then
          some MappingKeyType.uint256
        else if ty == "bytes32" || ty == "bytes4" then
          some MappingKeyType.bytes32
        else
          none
      let keyType? := keyOf kTy
      -- `mapping(K1 => mapping(K2 => ... V))`: each inner mapping is reached through the key
      -- before it (`keccak256(k1 . memberSlot)`, then `keccak256(k2 . thatSlot)`, ...). `V` is
      -- the value after the last key; `none` when an inner key type is unsupported.
      let mut vNode := vNode
      let mut vTy := vTy
      let mut innerKeyTypes? : Option (List MappingKeyType) := some []
      while optStr vNode "nodeType" == some "Mapping" do
        let innerKeyTy ← mType (← mField vNode "keyType")
        innerKeyTypes? := do return (← innerKeyTypes?) ++ [← keyOf innerKeyTy]
        vNode ← mField vNode "valueType"
        vTy ← mType vNode
      -- A dynamic storage array value `T[]`: its length word is at the leaf slot. A `T` the
      -- dynamic-array members also admit gets element access; any other `T` (a struct with
      -- `string`/`bytes` members, ...) is read only through `.length`.
      let valueDynamicArray? : Option StructDynamicArrayInfo ←
        if innerKeyTypes?.isNone || optStr vNode "nodeType" != some "ArrayTypeName" ||
            (field? vNode "length").any (!·.isNull) then
          pure none
        else do
          let baseNode ← mField vNode "baseType"
          let baseTy ← mType baseNode
          let lengthOnly : StructDynamicArrayInfo :=
            { member := "", solcType := vTy, wordOffset := 0, elemType := baseTy,
              modelElemType := .uint256, abiKind := .bytes32, lengthOnly := true }
          if let some (eTy, mTy', aKind) := dynamicStorageArrayElement? baseTy then
            pure (some { member := "", solcType := vTy, wordOffset := 0, elemType := eTy,
                         modelElemType := mTy', abiKind := aKind })
          else if baseTy.startsWith "struct " && !baseTy.contains "[" then do
            let elemSid ← refInt baseNode
            if elemSid < 0 || !(← get).structs.contains elemSid.toNat then
              pure (some lengthOnly)
            else
              let elemInfo? ← tryQuietly (some <$> resolveRawStructInfo elemSid.toNat mNode resolving) none
              match elemInfo? with
              | some elemInfo =>
                  if elemInfo.mappings.isEmpty && elemInfo.dynamicArrays.isEmpty &&
                      elemInfo.subStructs.isEmpty && elemInfo.opaqueMemberNames.isEmpty &&
                      !elemInfo.scalars.isEmpty && elemInfo.wordCount > 0 then
                    pure (some { member := "", solcType := vTy, wordOffset := 0, elemType := baseTy,
                                 modelElemType := .uint256, abiKind := .bytes32,
                                 elemStructId := some elemSid.toNat })
                  else pure (some lengthOnly)
              | none => pure (some lengthOnly)
          else
            pure (some lengthOnly)
      let valueBytes? : Option Bool :=
        if vTy == "bytes" then some false else if vTy == "string" then some true else none
      let value? : Option (Nat × Bool × Option Nat) ←
        if innerKeyTypes?.isNone then
          pure none
        else if valueDynamicArray?.isSome || valueBytes?.isSome then
          pure (some (256, false, none))
        else if vTy.startsWith "uint" then
          pure ((bitsOf vTy).map fun w => (w, false, none))
        else if vTy == "int256" || vTy == "int" || vTy == "bytes32" then
          pure (some (256, false, none))
        else if vTy == "address" || vTy == "address payable" || vTy.startsWith "contract " then
          pure (some (160, false, none))
        else if vTy == "bool" then
          pure (some (8, true, none))
        else if vTy.startsWith "enum " then
          pure (some (8, false, none))
        else if vTy.startsWith "struct " && !vTy.contains "[" then do
          let valSid ← refInt vNode
          unless valSid >= 0 && (← get).structs.contains valSid.toNat do
            failAt mNode s!"unsupported struct mapping value type {vTy}"
          -- A value struct that is already being resolved leaves the member opaque.
          if resolving.contains valSid.toNat then
            pure none
          else
            -- So does one that cannot be resolved: the rest of the enclosing struct stays usable.
            tryQuietly (do
              let _ ← resolveRawStructInfo valSid.toNat mNode resolving
              pure (some (256, false, some valSid.toNat))) none
        else
          pure none
      -- A mapping member always takes one whole slot of its own.
      if currByte > 0 then
        currWord := currWord + 1
        currByte := 0
      let wordOffset := currWord
      currWord := currWord + 1
      match keyType?, value? with
      | some keyType, some (valueWidth, booleanValue, valueStructId?) =>
          mappings := mappings.push {
            member := mName
            solcType := mTy
            wordOffset
            keyType
            valueWidth
            booleanValue
            valueStructId := valueStructId?
            innerKeyTypes := innerKeyTypes?.getD []
            valueDynamicArray := valueDynamicArray?
            valueBytes := valueBytes?
          }
      | _, _ => opaqueMemberNames := opaqueMemberNames.push mName
    else if mTy == "string" || mTy == "bytes" then
      -- Dynamic byte arrays also take one whole slot; their contents live elsewhere.
      if currByte > 0 then
        currWord := currWord + 1
        currByte := 0
      bytesMembers := bytesMembers.push {
        member := mName
        wordOffset := currWord
        isString := mTy == "string"
      }
      currWord := currWord + 1
      opaqueMemberNames := opaqueMemberNames.push mName
    else if optStr mTyNode "nodeType" == some "ArrayTypeName" && (field? mTyNode "length").isNone then
      let baseNode ← mField mTyNode "baseType"
      let baseTy ← mType baseNode
      -- Whatever its elements, `T[]` is one length word in a slot of its own. An element struct
      -- of scalars and `string`/`bytes` is reached as a raw-slot struct, but the array's own
      -- `push`, `pop`, copies and `delete` handle flat scalar structs only.
      let (elemTy, modelElemTy, abiKind, elemStructId?, lengthOnly) ←
        if let some (eTy, mTy', aKind) := dynamicStorageArrayElement? baseTy then
          pure (eTy, mTy', aKind, none, false)
        else do
          let elemStruct? : Option (Nat × Bool) ←
            if baseTy.startsWith "struct " && !baseTy.contains "[" then do
              let elemSid ← refInt baseNode
              let elemInfo? ←
                tryQuietly (some <$> resolveRawStructInfo elemSid.toNat mNode resolving) none
              pure <| elemInfo?.bind fun elemInfo =>
                if elemInfo.mappings.isEmpty && elemInfo.dynamicArrays.isEmpty &&
                    elemInfo.subStructs.isEmpty && elemInfo.wordCount > 0 &&
                    elemInfo.opaqueMemberNames.all (fun m =>
                      elemInfo.bytesMembers.any (·.member == m)) then
                  some (elemSid.toNat, !elemInfo.bytesMembers.isEmpty)
                else none
            else pure none
          pure (baseTy, ParamType.uint256, SolidityAbi.ScalarKind.bytes32,
            elemStruct?.map (·.1), (elemStruct?.map (·.2)).getD true)
      if currByte > 0 then
        currWord := currWord + 1
        currByte := 0
      let wordOffset := currWord
      currWord := currWord + 1
      dynamicArrays := dynamicArrays.push {
        member := mName
        solcType := mTy
        wordOffset
        elemType := elemTy
        modelElemType := modelElemTy
        abiKind
        elemStructId := elemStructId?
        lengthOnly
      }
    else if optStr mTyNode "nodeType" == some "ArrayTypeName" &&
        ((field? mTyNode "length").any (!·.isNull)) then
      -- `T[N]` with a supported 1D value type `T`: laid out in place from a fresh slot and
      -- recorded in `fixedArrays` for indexed element access; other static arrays
      -- (`address[2][3]`, `S[4]`, user-defined value types) stay opaque and only advance `currWord`
      -- by solc's footprint so later members land at their true slots.
      let (baseNode, dims) ← arrayTypeShape mTyNode
      let baseTy ← mType baseNode
      let elem? := if dims.length == 1 then dynamicStorageArrayElement? baseTy else none
      let length? := dims.head?.join.filter (· > 0)
      match elem?, length? with
      | some (elemTy, _, _), some length =>
          let (bits, perWord, _) := dynamicStorageArrayElemLayout elemTy
          if currByte > 0 then
            currWord := currWord + 1
            currByte := 0
          let wordOffset := currWord
          currWord := currWord + (length + perWord - 1) / perWord
          fixedArrays := fixedArrays.push {
            member := mName
            solcType := mTy
            wordOffset
            byteOffset := 0
            length
            elementWidth := bits
            arrayType := mTy
            elemType := elemTy
          }
          opaqueMemberNames := opaqueMemberNames.push mName
      | _, _ =>
          let functionBytes? := functionTypeBytes? baseNode
          let baseWords? ←
            -- Below a dynamic dimension the element type does not matter: `T[]` is one slot.
            if dims.contains none then pure (some 1)
            else if baseTy.startsWith "struct " then do
              let elemSid ← refInt baseNode
              unless elemSid >= 0 && (← get).structs.contains elemSid.toNat do
                failAt mNode s!"unsupported storage struct member {mName} : {mTy}"
              pure (some (← resolveRawStructInfo elemSid.toNat mNode resolving).wordCount)
            else if baseTy == "string" || baseTy == "bytes" ||
                optStr baseNode "nodeType" == some "Mapping" then
              pure (some 1)
            else pure none
          -- Only the size of the element matters: a function packs as an integer of its size.
          let sizedTy :=
            if let some bytes := functionBytes? then s!"uint{8 * bytes}"
            else if baseWords?.isSome then "struct"
            else baseTy
          let dimsText := String.join (dims.map fun | some n => s!"[{n}]" | none => "[]")
          let some words := staticArrayStorageWords? (sizedTy ++ dimsText) baseWords?
            | failAt mNode s!"unsupported storage struct member {mName} : {mTy}"
          if currByte > 0 then
            currWord := currWord + 1
            currByte := 0
          currWord := currWord + words
          opaqueMemberNames := opaqueMemberNames.push mName
          if baseWords?.isSome || functionBytes?.isSome then
            opaqueMemberTypes := opaqueMemberTypes.push (mName, mTy)
    else if mTy.startsWith "struct " && !mTy.contains "[" then
      let subSid ← refInt mTyNode
      unless subSid >= 0 && (← get).structs.contains subSid.toNat do
        failAt mNode s!"unresolved nested storage struct member {mName} : {mTy}"
      let subInfo ← resolveRawStructInfo subSid.toNat mNode resolving
      if currByte > 0 then
        currWord := currWord + 1
        currByte := 0
      let wordOffset := currWord
      currWord := currWord + subInfo.wordCount
      subStructs := subStructs.push {
        member := mName
        structId := subSid.toNat
        wordOffset
      }
    else if let some byteWidth := functionTypeBytes? mTyNode then
      -- A function pointer packs like any value type; it is never read or written.
      if currByte + byteWidth > 32 then
        currWord := currWord + 1
        currByte := 0
      currByte := currByte + byteWidth
      if currByte == 32 then
        currWord := currWord + 1
        currByte := 0
      opaqueMemberNames := opaqueMemberNames.push mName
      opaqueMemberTypes := opaqueMemberTypes.push (mName, mTy)
    else
      let (bitWidth, isBool) ←
        if mTy.startsWith "uint" then
          match bitsOf mTy with
          | some w => pure (w, false)
          | none => failAt mNode s!"unsupported storage struct member {mName} : {mTy}"
        else if mTy.startsWith "int" then
          match signedBitsOf mTy with
          | some w => pure (w, false)
          | none => failAt mNode s!"unsupported storage struct member {mName} : {mTy}"
        else if mTy == "bytes32" then
          pure (256, false)
        else if let some n := fixedBytesWidth? mTy then
          -- `bytesN` (N < 32) packs as `N` bytes; the read/write helpers move the value
          -- between its left-aligned word and its right-aligned storage lane.
          pure (8 * n, false)
        else if mTy == "address" || mTy == "address payable" || mTy.startsWith "contract " then
          pure (160, false)
        else if mTy == "bool" then
          pure (8, true)
        else if mTy.startsWith "enum " then
          pure (8, false)
        else
          failAt mNode s!"unsupported storage struct member {mName} : {mTy}"
      let byteWidth := bitWidth / 8
      if currByte + byteWidth > 32 then
        currWord := currWord + 1
        currByte := 0
      let wordOffset := currWord
      let byteOffset := currByte
      currByte := currByte + byteWidth
      if currByte == 32 then
        currWord := currWord + 1
        currByte := 0
      scalars := scalars.push {
        member := mName
        ty := mTy
        wordOffset
        byteOffset
        bitWidth
        isBool
      }
  let wordCount := if currByte > 0 then currWord + 1 else currWord
  return { structId, structName := sName, scalars, mappings, dynamicArrays, subStructs, bytesMembers, wordCount, opaqueMemberNames,
           opaqueMemberTypes, fixedArrays }

/-- Width and boolean flag of a scalar storage-layout value type `valKey` stored as the leaf
of a struct-member mapping: `bool` (8 bits, boolean), `address` / contract types (160),
`bytes32` / `int256` (256) and `uintN` (`N`), after resolving user-defined value types.
Enums, signed narrow integers, structs, arrays and nested mappings are `none`. -/
def structMappingScalarLeaf? (types : Json) (valKey : String) : M (Option (Nat × Bool)) := do
  if valKey.startsWith "t_enum(" then return none
  let some leafTy := field? types valKey | return none
  unless (field? leafTy "members").isNone && (optStr leafTy "base").isNone do return none
  unless (← mStr (← mField leafTy "encoding")) == "inplace" do return none
  let rawLeafLabel ← mStr (← mField leafTy "label")
  let leafLabel := (← get).userValueTypes.find? rawLeafLabel |>.getD rawLeafLabel
  let width? : Option Nat :=
    if leafLabel == "bool" then some 8
    else if leafLabel == "address" || leafLabel == "address payable" || leafLabel.startsWith "contract " then some 160
    else if leafLabel == "bytes32" || leafLabel == "int256" || leafLabel == "int" then some 256
    else if leafLabel.startsWith "uint" then
      match (leafLabel.drop 4).toNat? with
      | some bits => if bits > 0 && bits ≤ 256 && bits % 8 == 0 then some bits else none
      | none => none
    else none
  let some width := width? | return none
  unless (← mNat (← mField leafTy "numberOfBytes")) * 8 == width do return none
  return some (width, leafLabel == "bool")

/-- `N` for a solc storage-layout type `t_bytesN` with `1 ≤ N < 32`; `none` otherwise (including
`t_bytes32` and the dynamic `t_bytes_storage`). -/
def layoutFixedBytesWidth? (solcType : String) : Option Nat := do
  guard (solcType.startsWith "t_bytes")
  let n ← (solcType.drop 7).toString.toNat?
  guard (1 ≤ n && n < 32)
  some n

partial def decodeStructLayoutMembers (name prefixStr : String) (baseWord : Nat) (types structTy : Json) :
    M (Array StructMember × Array String × Array String × Array String × Array StructFixedArrayInfo × Array StructMappingInfo × Array StructDynamicArrayInfo × Array RawStructBytesMemberInfo × Array (String × Nat) × Array (String × Nat) ×
      Array (String × Nat)) := do
  let members ← mArr (← mField structTy "members")
  let mut members' : Array StructMember := #[]
  let mut names : Array String := #[]
  let mut skipped : Array String := #[]
  let mut booleanMembers : Array String := #[]
  let mut structFixedArrays : Array StructFixedArrayInfo := #[]
  let mut structMappings : Array StructMappingInfo := #[]
  let mut structDynamicArrays : Array StructDynamicArrayInfo := #[]
  let mut structBytesMembers : Array RawStructBytesMemberInfo := #[]
  let mut subStructs : Array (String × Nat) := #[]
  let mut signedMembers : Array (String × Nat) := #[]
  let mut fixedBytesMembers : Array (String × Nat) := #[]
  for m in members do
    let rawLabel ← mStr (← mField m "label")
    let qualLabel := if prefixStr == "" then rawLabel else s!"{prefixStr}.{rawLabel}"
    let rawSolcType ← mStr (← mField m "type")
    let solcType := normalizeSolcLayoutType (← get) rawSolcType
    let relWord ← mNat (← mField m "slot")
    let word := baseWord + relWord
    let byteOff ← mNat (← mField m "offset")
    if solcType.startsWith "t_struct(" then
      let some subTy := field? types rawSolcType
        | throwError "missing nested struct layout type {rawSolcType}"
      if byteOff == 0 && (← mStr (← mField subTy "encoding")) == "inplace" && (field? subTy "members").isSome then
        if let some sid := resolveStructIdFromSolcType? (← get) rawSolcType then
          subStructs := subStructs.push (qualLabel, sid)
          let (subMembers, subNames, subSkipped, subBools, subFixed, subMaps, subDyns, subBytes, subSubs, subSigned,
              subFixedBytes) ←
            decodeStructLayoutMembers name qualLabel word types subTy
          members' := members' ++ subMembers
          names := names ++ subNames
          skipped := skipped ++ subSkipped
          booleanMembers := booleanMembers ++ subBools
          structFixedArrays := structFixedArrays ++ subFixed
          structMappings := structMappings ++ subMaps
          structDynamicArrays := structDynamicArrays ++ subDyns
          structBytesMembers := structBytesMembers ++ subBytes
          subStructs := subStructs ++ subSubs
          signedMembers := signedMembers ++ subSigned
          fixedBytesMembers := fixedBytesMembers ++ subFixedBytes
        else
          let item : OpaqRec := ⟨name, qualLabel, rawSolcType, word, byteOff⟩
          modify fun e => { e with opaqueMembers := e.opaqueMembers.push item }
          skipped := skipped.push qualLabel
      else
        let item : OpaqRec := ⟨name, qualLabel, rawSolcType, word, byteOff⟩
        modify fun e => { e with opaqueMembers := e.opaqueMembers.push item }
        skipped := skipped.push qualLabel
    else if solcType.startsWith "t_array" then
      let item : OpaqRec := ⟨name, qualLabel, rawSolcType, word, byteOff⟩
      modify fun e => { e with opaqueMembers := e.opaqueMembers.push item }
      let fixedInfo? : Option StructFixedArrayInfo ← (do
        let some arrTy := field? types rawSolcType | return none
        unless (← mStr (← mField arrTy "encoding")) == "inplace" && byteOff == 0 do
          return none
        let some baseKey := optStr arrTy "base" | return none
        let arrLabel ← mStr (← mField arrTy "label")
        let [elemLabel, suffix] := arrLabel.splitOn "["
          | return none
        unless suffix.endsWith "]" do return none
        let some length := (suffix.dropEnd 1).toNat? | return none
        unless length > 0 do return none
        let some base := field? types baseKey | return none
        let baseLabel ← mStr (← mField base "label")
        unless elemLabel == baseLabel && baseLabel.startsWith "uint" do
          return none
        let some width := bitsOf baseLabel | return none
        unless width > 0 && width ≤ 256 && width % 8 == 0 do
          return none
        unless (← mStr (← mField base "encoding")) == "inplace" &&
            (← mNat (← mField base "numberOfBytes")) * 8 == width do
          return none
        let perWord := 256 / width
        let words := (length + perWord - 1) / perWord
        unless (← mNat (← mField arrTy "numberOfBytes")) == words * 32 do
          return none
        return some {
          member := qualLabel
          solcType := rawSolcType
          wordOffset := word
          byteOffset := byteOff
          length
          elementWidth := width
          arrayType := arrLabel
        })
      let dynInfo? : Option StructDynamicArrayInfo ← (do
        let some arrTy := field? types rawSolcType | return none
        unless (← mStr (← mField arrTy "encoding")) == "dynamic_array" && byteOff == 0 &&
            (← mNat (← mField arrTy "numberOfBytes")) == 32 do
          return none
        let some baseKey := optStr arrTy "base" | return none
        let some base := field? types baseKey | return none
        unless (← mStr (← mField base "encoding")) == "inplace" do
          return none
        let rawBaseLabel ← mStr (← mField base "label")
        let baseLabel := (← get).userValueTypes.find? rawBaseLabel |>.getD rawBaseLabel
        if let some (elemTy, modelElemTy, abiKind) := dynamicStorageArrayElement? baseLabel then
          let (elemBits, _, _) := dynamicStorageArrayElemLayout elemTy
          unless (← mNat (← mField base "numberOfBytes")) * 8 == elemBits do
            return none
          return some {
            member := qualLabel
            solcType := rawSolcType
            wordOffset := word
            elemType := elemTy
            modelElemType := modelElemTy
            abiKind
          }
        if (normalizeSolcLayoutType (← get) baseKey).startsWith "t_struct(" then
          let some sid := resolveStructIdFromSolcType? (← get) baseKey | return none
          let some rawInfo ← tryQuietly (some <$> resolveRawStructInfo sid Json.null) none | return none
          unless rawInfo.mappings.isEmpty && rawInfo.dynamicArrays.isEmpty &&
              rawInfo.subStructs.isEmpty && rawInfo.opaqueMemberNames.isEmpty &&
              !rawInfo.scalars.isEmpty && rawInfo.wordCount > 0 do
            return none
          unless (← mNat (← mField base "numberOfBytes")) == rawInfo.wordCount * 32 do
            return none
          return some {
            member := qualLabel
            solcType := rawSolcType
            wordOffset := word
            elemType := rawBaseLabel
            modelElemType := .uint256
            abiKind := .bytes32
            elemStructId := some sid
          }
        return none)
      match fixedInfo?, dynInfo? with
      | some fixedInfo, _ => structFixedArrays := structFixedArrays.push fixedInfo
      | none, some dynInfo => structDynamicArrays := structDynamicArrays.push dynInfo
      | none, none => skipped := skipped.push qualLabel
    else if solcType.startsWith "t_mapping" then
      let item : OpaqRec := ⟨name, qualLabel, rawSolcType, word, byteOff⟩
      modify fun e => { e with opaqueMembers := e.opaqueMembers.push item }
      let mapInfo? : Option StructMappingInfo ← (do
        let some mapTy := field? types rawSolcType | return none
        unless (← mStr (← mField mapTy "encoding")) == "mapping" && byteOff == 0 &&
            (← mNat (← mField mapTy "numberOfBytes")) == 32 do
          return none
        let keyStr := normalizeSolcLayoutType (← get) (← mStr (← mField mapTy "key"))
        let some keyType ← tryQuietly (some <$> liftM (mappingKey keyStr)) none | return none
        let valKey ← mStr (← mField mapTy "value")
        -- An enum key may be dirty in assembly; hashing it requires validation.
        if valKey.startsWith "t_enum(" && keyStr.startsWith "t_enum(" then return none
        let some leafTy := field? types valKey | return none
        -- `mapping(K1 => mapping(K2 => V))` with a scalar `V`: indexing the member with `K1`
        -- yields the inner mapping at keccak256(k1 . memberSlot), indexed in turn with `K2`.
        if (← mStr (← mField leafTy "encoding")) == "mapping" then
          unless (← mNat (← mField leafTy "numberOfBytes")) == 32 do return none
          let innerKeyStr := normalizeSolcLayoutType (← get) (← mStr (← mField leafTy "key"))
          if innerKeyStr.startsWith "t_enum(" then return none
          let some innerKeyType ← tryQuietly (some <$> liftM (mappingKey innerKeyStr)) none | return none
          let innerValKey ← mStr (← mField leafTy "value")
          if (normalizeSolcLayoutType (← get) innerValKey).startsWith "t_struct(" then
            let some valSid := resolveStructIdFromSolcType? (← get) innerValKey | return none
            let some _ ← tryQuietly (some <$> resolveRawStructInfo valSid Json.null) none | return none
            return some {
              member := qualLabel
              solcType := rawSolcType
              wordOffset := word
              keyType
              valueWidth := 256
              booleanValue := false
              valueStructId := some valSid
              innerKeyTypes := [innerKeyType]
            }
          let some (width, isBool) ← structMappingScalarLeaf? types innerValKey | return none
          return some {
            member := qualLabel
            solcType := rawSolcType
            wordOffset := word
            keyType
            valueWidth := width
            booleanValue := isBool
            innerKeyTypes := [innerKeyType]
          }
        if (normalizeSolcLayoutType (← get) valKey).startsWith "t_struct(" then
          let some valSid := resolveStructIdFromSolcType? (← get) valKey | return none
          let some _ ← tryQuietly (some <$> resolveRawStructInfo valSid Json.null) none | return none
          return some {
            member := qualLabel
            solcType := rawSolcType
            wordOffset := word
            keyType
            valueWidth := 256
            booleanValue := false
            valueStructId := some valSid
          }
        unless (field? leafTy "members").isNone && (optStr leafTy "base").isNone do
          return none
        unless (← mStr (← mField leafTy "encoding")) == "inplace" do
          return none
        let rawLeafLabel ← mStr (← mField leafTy "label")
        let leafLabel := (← get).userValueTypes.find? rawLeafLabel |>.getD rawLeafLabel
        let width? : Option Nat :=
          if leafLabel == "bool" || valKey.startsWith "t_enum(" then some 8
          else if leafLabel == "address" || leafLabel == "address payable" || leafLabel.startsWith "contract " then some 160
          else if leafLabel == "bytes32" || leafLabel == "int256" || leafLabel == "int" then some 256
          else if leafLabel.startsWith "uint" then
            match (leafLabel.drop 4).toNat? with
            | some bits => if bits > 0 && bits ≤ 256 && bits % 8 == 0 then some bits else none
            | none => none
          else none
        let some width := width? | return none
        unless (← mNat (← mField leafTy "numberOfBytes")) * 8 == width do
          return none
        return some {
          member := qualLabel
          solcType := rawSolcType
          wordOffset := word
          keyType
          valueWidth := width
          booleanValue := leafLabel == "bool"
        })
      match mapInfo? with
      | some mapInfo => structMappings := structMappings.push mapInfo
      | none => skipped := skipped.push qualLabel
    else if solcType == "t_string_storage" || solcType == "t_bytes_storage" then
      -- A `string` / `bytes` member owns one whole slot (length or short-string word); its
      -- contents live at keccak256 of that slot. Direct member access remains rejected in this
      -- slice while whole-struct storage copy and `delete` lower the member using its exact slot
      -- offset; sibling members keep solc's slot and offset from the layout.
      let some bytesTy := field? types rawSolcType
        | throwError "missing storage layout type {rawSolcType}"
      unless byteOff == 0 && (← mStr (← mField bytesTy "encoding")) == "bytes" &&
          (← mNat (← mField bytesTy "numberOfBytes")) == 32 do
        throwError "unsupported layout member {qualLabel} : {rawSolcType}"
      let item : OpaqRec := ⟨name, qualLabel, rawSolcType, word, byteOff⟩
      modify fun e => { e with opaqueMembers := e.opaqueMembers.push item }
      structBytesMembers := structBytesMembers.push {
        member := qualLabel
        wordOffset := word
        isString := solcType == "t_string_storage"
      }
    else if solcType == "t_bool" || solcType == "t_address" || solcType == "t_address_payable" ||
        solcType.startsWith "t_contract(" || solcType == "t_bytes32" || solcType == "t_int256" ||
        solcType.startsWith "t_uint" || solcType.startsWith "t_int" || solcType.startsWith "t_enum(" then
      let bits ←
        if solcType == "t_bool" || solcType.startsWith "t_enum(" then pure 8
        else if solcType == "t_address" || solcType == "t_address_payable" || solcType.startsWith "t_contract(" then pure 160
        else if solcType == "t_bytes32" || solcType == "t_int256" then pure 256
        else if solcType.startsWith "t_uint" then do
          let some b := (solcType.drop 6).toNat? | throwError "bad uint {solcType}"
          unless b > 0 && b ≤ 256 && b % 8 == 0 do throwError "bad uint {solcType}"
          pure b
        else do
          let some b := (solcType.drop 5).toNat? | throwError "bad int {solcType}"
          unless b > 0 && b ≤ 256 && b % 8 == 0 do throwError "bad int {solcType}"
          pure b
      if solcType.startsWith "t_enum(" then
        modify fun e => { e with enumStructFields := name :: e.enumStructFields }
      let bitOff := byteOff * 8
      unless bitOff + bits ≤ 256 do throwError "packed field {qualLabel} does not fit in a word"
      let packed : Option PackedBits :=
        if bits == 256 && bitOff == 0 then none else some { offset := bitOff, width := bits }
      let ty : StructMemberType := if bits == 16 then .uint16 else .uint256
      members' := members'.push { name := qualLabel, ty, wordOffset := word, packed }
      names := names.push qualLabel
      if solcType == "t_bool" then
        booleanMembers := booleanMembers.push qualLabel
      else if solcType.startsWith "t_int" && bits < 256 then
        signedMembers := signedMembers.push (qualLabel, bits)
    else if let some n := layoutFixedBytesWidth? solcType then
      -- `bytesN` (N < 32): an `N`-byte lane at solc's offset, holding the value's `N` high
      -- bytes right-aligned; member reads and writes shift between lane and value.
      unless byteOff * 8 + 8 * n ≤ 256 do throwError "packed field {qualLabel} does not fit in a word"
      members' := members'.push
        { name := qualLabel, ty := .uint256, wordOffset := word,
          packed := some { offset := byteOff * 8, width := 8 * n } }
      names := names.push qualLabel
      fixedBytesMembers := fixedBytesMembers.push (qualLabel, n)
    else
      throwError "unsupported layout member {qualLabel} : {rawSolcType}"
  pure (members', names, skipped, booleanMembers, structFixedArrays, structMappings, structDynamicArrays,
    structBytesMembers, subStructs, signedMembers, fixedBytesMembers)

def rawStructMemberSlot (baseSlot : Expr) (wordOffset : Nat) : Expr :=
  if wordOffset == 0 then baseSlot else .add baseSlot (.literal wordOffset)

def computeSPathBaseSlot (path : SPath) (info : FieldInfo) (wordOffset : Nat) (at_ : Json) :
    M (Array Stmt × Expr) := do
  modify fun e => { e with encodingMemory := true }
  let (count, baseStmts, baseSlot) ← match path with
    | .zero _ => do
        let bSlot ← fresh
        pure (0, #[Stmt.letVar bSlot (.literal info.slot)], bSlot)
    | .one _ k1 => do
        let bSlot ← fresh
        let stmts : Array Stmt := #[
          .mstore (.literal 0) k1,
          .mstore (.literal 32) (.literal info.slot),
          .letVar bSlot (.keccak256 (.literal 0) (.literal 64))
        ]
        pure (1, stmts, bSlot)
    | .two _ k1 k2 => do
        let outerSlot ← fresh
        let bSlot ← fresh
        let stmts : Array Stmt := #[
          .mstore (.literal 0) k1,
          .mstore (.literal 32) (.literal info.slot),
          .letVar outerSlot (.keccak256 (.literal 0) (.literal 64)),
          .mstore (.literal 0) k2,
          .mstore (.literal 32) (.localVar outerSlot),
          .letVar bSlot (.keccak256 (.literal 0) (.literal 64))
        ]
        pure (2, stmts, bSlot)
    | .outer _ _ | .rawSlot _ _ | .bytesSlot _ _ =>
        failAt at_ "storage struct member access requires all outer mapping keys"
  unless info.keyCount == count do
    failAt at_ "storage struct mapping key count differs"
  let slotExpr :=
    if wordOffset == 0 then Expr.localVar baseSlot
    else .add (.localVar baseSlot) (.literal wordOffset)
  return (baseStmts, slotExpr)

/-- Storage-to-storage `string`/`bytes` copy matching solc's
`copy_byte_array_to_storage_from_storage`: runtime self-copy guard (`dst == src`),
storage-length validation (`Panic(0x22)` / `Panic(0x41)`), stale tail-slot cleanup,
and short/long copy. -/
def lowerStorageBytesCopyFromStorage (dstSlot srcSlot : Expr) : M (Array Stmt) := do
  modify fun e => { e with usedRawStorage := true, encodingMemory := true }
  let dstS ← fresh
  let srcS ← fresh
  let srcRaw ← fresh
  let srcOutOfPlace ← fresh
  let newLen ← fresh
  let oldRaw ← fresh
  let oldOutOfPlace ← fresh
  let oldLen ← fresh
  let cleanupDataSlot ← fresh
  let oldSlotCount ← fresh
  let newSlotCount ← fresh
  let clearCount ← fresh
  let clearIdx ← fresh
  let srcDataSlot ← fresh
  let dstDataSlot ← fresh
  let fullWords ← fresh
  let copyIdx ← fresh
  let remBytes ← fresh
  let lastWord ← fresh
  let shortWord ← fresh
  let maskDynamic (data bytes : Expr) : Expr :=
    .bitAnd data (.bitNot (.shr (.mul (.literal 8) bytes) (.bitNot (.literal 0))))
  let extractLen (rawVar outVar lenVar : String) : List Stmt := [
    .letVar outVar (.bitAnd (.localVar rawVar) (.literal 1)),
    .letVar lenVar (.div (.localVar rawVar) (.literal 2)),
    .ite (.eq (.localVar outVar) (.literal 0))
      [.assignVar lenVar (.bitAnd (.localVar lenVar) (.literal 0x7f))]
      [],
    .ite (.eq (.localVar outVar) (.lt (.localVar lenVar) (.literal 32)))
      [.panicCode (.literal 0x22)]
      []
  ]
  let cleanupStmts : List Stmt := [
    .ite (.gt (.localVar oldLen) (.literal 31))
      [ .ite (.gt (.localVar oldLen) (.localVar newLen))
          [ .mstore (.literal 0) (.localVar dstS),
            .letVar cleanupDataSlot (.keccak256 (.literal 0) (.literal 32)),
            .letVar oldSlotCount (.div (.add (.localVar oldLen) (.literal 31)) (.literal 32)),
            .letVar newSlotCount (.div (.add (.localVar newLen) (.literal 31)) (.literal 32)),
            .ite (.lt (.localVar newLen) (.literal 32))
              [.assignVar newSlotCount (.literal 0)]
              [],
            .letVar clearCount (.sub (.localVar oldSlotCount) (.localVar newSlotCount)),
            .forEach clearIdx (.localVar clearCount) [
              .setStorageArrayElement rawStorageFieldName
                (.add (.add (.localVar cleanupDataSlot) (.localVar newSlotCount)) (.localVar clearIdx))
                (.literal 0)
            ] ]
          [] ]
      []
  ]
  let writeLongStmts : List Stmt := [
    .mstore (.literal 0) (.localVar srcS),
    .letVar srcDataSlot (.keccak256 (.literal 0) (.literal 32)),
    .mstore (.literal 0) (.localVar dstS),
    .letVar dstDataSlot (.keccak256 (.literal 0) (.literal 32)),
    .letVar fullWords (.div (.localVar newLen) (.literal 32)),
    .forEach copyIdx (.localVar fullWords) [
      .setStorageArrayElement rawStorageFieldName
        (.add (.localVar dstDataSlot) (.localVar copyIdx))
        (.storageArrayElement rawStorageFieldName (.add (.localVar srcDataSlot) (.localVar copyIdx)))
    ],
    .letVar remBytes (.bitAnd (.localVar newLen) (.literal 0x1f)),
    .ite (.gt (.localVar remBytes) (.literal 0))
      [ .letVar lastWord (.storageArrayElement rawStorageFieldName (.add (.localVar srcDataSlot) (.localVar fullWords))),
        .setStorageArrayElement rawStorageFieldName
          (.add (.localVar dstDataSlot) (.localVar fullWords))
          (maskDynamic (.localVar lastWord) (.localVar remBytes)) ]
      [],
    .setStorageArrayElement rawStorageFieldName (.localVar dstS)
      (.add (.mul (.localVar newLen) (.literal 2)) (.literal 1))
  ]
  let writeShortStmts : List Stmt := [
    .letVar shortWord (.literal 0),
    .ite (.gt (.localVar newLen) (.literal 0))
      [ .assignVar shortWord (maskDynamic (.localVar srcRaw) (.localVar newLen)) ]
      [],
    .setStorageArrayElement rawStorageFieldName (.localVar dstS)
      (.bitOr (.localVar shortWord) (.mul (.localVar newLen) (.literal 2)))
  ]
  let copyBody : List Stmt :=
    [.letVar srcRaw (.storageArrayElement rawStorageFieldName (.localVar srcS))] ++
    extractLen srcRaw srcOutOfPlace newLen ++
    [ .ite (.gt (.localVar newLen) (.literal 0xffffffffffffffff))
        [.panicCode (.literal 0x41)]
        [],
      .letVar oldRaw (.storageArrayElement rawStorageFieldName (.localVar dstS)) ] ++
    extractLen oldRaw oldOutOfPlace oldLen ++
    cleanupStmts ++
    [ .ite (.gt (.localVar newLen) (.literal 31))
        writeLongStmts
        writeShortStmts ]
  return #[
    .letVar dstS dstSlot,
    .letVar srcS srcSlot,
    .ite (.eq (.localVar dstS) (.localVar srcS))
      []
      copyBody
  ]

def readStorageDynamicArrayLength (pre : Array Stmt) (fieldName : String) (slotExpr : Expr) : M Val := do
  let raw := if fieldName != "" then Expr.storage fieldName else Expr.storageArrayElement rawStorageFieldName slotExpr
  if fieldName != "" then
    markField fieldName
  else
    modify fun e => { e with usedRawStorage := true }
  let dest ← fresh
  pure { pre := pre.push (.letVar dest raw), expr := .localVar dest }

def storageDynamicStructElementPath (pre : Array Stmt) (fieldName : String) (slotExpr : Expr)
    (elemSid : Nat) (indexExpr : Expr) (at_ : Json) (oobStmt : Stmt := .panicCode (.literal 0x32)) :
    M (Array Stmt × SPath) := do
  modify fun e => { e with encodingMemory := true, usedRawStorage := true }
  if fieldName != "" then
    markField fieldName
  let rawInfo ← resolveRawStructInfo elemSid at_
  let capturedIdx ← fresh
  let lenVal ← readStorageDynamicArrayLength (pre.push (.letVar capturedIdx indexExpr)) fieldName slotExpr
  let baseDataSlot ← fresh
  let elemSlot ← fresh
  let idxExpr := Expr.localVar capturedIdx
  let wordOff := if rawInfo.wordCount == 1 then idxExpr else Expr.mul idxExpr (.literal rawInfo.wordCount)
  let stmts : Array Stmt := #[
    .ite (.lt idxExpr lenVal.expr) [] [oobStmt],
    .mstore (.literal 0) slotExpr,
    .letVar baseDataSlot (.keccak256 (.literal 0) (.literal 32)),
    .letVar elemSlot (.add (.localVar baseDataSlot) wordOff)
  ]
  return (lenVal.pre ++ stmts, .rawSlot elemSid (.localVar elemSlot))

def writeStorageDynamicArrayElementAtUnchecked (baseDataSlot : String) (elemTy : String)
    (indexExpr valExpr : Expr) (deleting : Bool) : M (Array Stmt) := do
  let (bits, perWord, isBool) := dynamicStorageArrayElemLayout elemTy
  let elemSlot ← fresh
  let wordOff := if perWord == 1 then indexExpr else Expr.div indexExpr (.literal perWord)
  let cleanVal :=
    if deleting then Expr.literal 0
    else if isBool then Expr.logicalNot (.logicalNot valExpr)
    else if bits < 256 then Expr.bitAnd valExpr (.literal (2 ^ bits - 1))
    else valExpr
  if bits == 256 && perWord == 1 then
    return #[
      .letVar elemSlot (.add (.localVar baseDataSlot) wordOff),
      .setStorageArrayElement rawStorageFieldName (.localVar elemSlot) cleanVal
    ]
  else
    let shiftBits :=
      if perWord == 1 then Expr.literal 0
      else Expr.mul (.mod indexExpr (.literal perWord)) (.literal bits)
    let elemMask :=
      if perWord == 1 then Expr.literal (2 ^ bits - 1)
      else Expr.shl shiftBits (.literal (2 ^ bits - 1))
    let invMask := Expr.bitNot elemMask
    let shiftedVal :=
      if deleting then Expr.literal 0
      else if perWord == 1 then cleanVal
      else Expr.shl shiftBits cleanVal
    let oldWord ← fresh
    let newWord :=
      if deleting then Expr.bitAnd (.localVar oldWord) invMask
      else Expr.bitOr (.bitAnd (.localVar oldWord) invMask) shiftedVal
    return #[
      .letVar elemSlot (.add (.localVar baseDataSlot) wordOff),
      .letVar oldWord (.storageArrayElement rawStorageFieldName (.localVar elemSlot)),
      .setStorageArrayElement rawStorageFieldName (.localVar elemSlot) newWord
    ]

def writeStorageDynamicArrayElement (pre : Array Stmt) (fieldName : String) (slotExpr : Expr)
    (elemTy : String) (indexExpr valExpr : Expr) (deleting : Bool) : M (Array Stmt) := do
  modify fun e => { e with encodingMemory := true, usedRawStorage := true }
  if fieldName != "" then
    markField fieldName
  let lenVal ← readStorageDynamicArrayLength pre fieldName slotExpr
  let baseDataSlot ← fresh
  let writeStmts ← writeStorageDynamicArrayElementAtUnchecked baseDataSlot elemTy indexExpr valExpr deleting
  let stmts : Array Stmt := #[
    .ite (.lt indexExpr lenVal.expr) [] [.panicCode (.literal 0x32)],
    .mstore (.literal 0) slotExpr,
    .letVar baseDataSlot (.keccak256 (.literal 0) (.literal 32))
  ] ++ writeStmts
  return lenVal.pre ++ stmts

def deleteStorageDynamicArray (pre : Array Stmt) (fieldName : String) (slotExpr : Expr)
    (elemTy : String) (elemStructId? : Option Nat := none) (at_ : Json := Json.null) : M (Array Stmt) := do
  modify fun e => { e with encodingMemory := true, usedRawStorage := true }
  if fieldName != "" then
    markField fieldName
  let lenVal ← readStorageDynamicArrayLength pre fieldName slotExpr
  let baseDataSlot ← fresh
  let wordCount ← fresh
  let loopIdx ← fresh
  let wordCountExpr ← match elemStructId? with
    | some elemSid => do
        let rawInfo ← resolveRawStructInfo elemSid at_
        pure (if rawInfo.wordCount == 1 then lenVal.expr else Expr.mul lenVal.expr (.literal rawInfo.wordCount))
    | none => do
        let (_, perWord, _) := dynamicStorageArrayElemLayout elemTy
        pure (if perWord == 1 then lenVal.expr
              else Expr.div (.add lenVal.expr (.literal (perWord - 1))) (.literal perWord))
  let writeLenStmt : Stmt :=
    if fieldName != "" then .setStorage fieldName (.literal 0)
    else .setStorageArrayElement rawStorageFieldName slotExpr (.literal 0)
  let stmts : Array Stmt := #[
    .mstore (.literal 0) slotExpr,
    .letVar baseDataSlot (.keccak256 (.literal 0) (.literal 32)),
    .letVar wordCount wordCountExpr,
    .forEach loopIdx (.localVar wordCount) [
      .setStorageArrayElement rawStorageFieldName (.add (.localVar baseDataSlot) (.localVar loopIdx)) (.literal 0)
    ],
    writeLenStmt
  ]
  return lenVal.pre ++ stmts

/-! ## Layer I: Universal Storage Layout MetaSpec -/

/-- True iff `path` is a raw storage slot reference (`SPath.rawSlot`). -/
def isRawSlotPath : SPath → Bool
  | .rawSlot _ _ => true
  | _ => false

/-- True iff `path` is a packed/dynamic bytes storage slot reference (`SPath.bytesSlot`). -/
def isBytesSlotPath : SPath → Bool
  | .bytesSlot _ _ => true
  | _ => false

/-- **Layer I MetaSpec** for `StorageLayout`:
1. `rawStructMemberSlot baseSlot 0 = baseSlot`.
2. For `w ≠ 0`, `rawStructMemberSlot baseSlot w = .add baseSlot (.literal w)`.
3. `appendSPathSub` preserves `SPath.rawSlot` and `SPath.bytesSlot`. -/
structure StorageLayoutMetaSpec (baseSlot : Expr) (w : Nat) (m : String) : Prop where
  zero_offset_identity :
    rawStructMemberSlot baseSlot 0 = baseSlot
  nonzero_offset_add :
    w ≠ 0 → rawStructMemberSlot baseSlot w = .add baseSlot (.literal w)
  rawSlot_append_invariant :
    ∀ sid e, appendSPathSub (.rawSlot sid e) m = .rawSlot sid e
  bytesSlot_append_invariant :
    ∀ pair isStr, appendSPathSub (.bytesSlot pair isStr) m = .bytesSlot pair isStr

/-- Universal theorem establishing `StorageLayoutMetaSpec` for all `(baseSlot, w, m)`. -/
theorem storageLayout_satisfies_metaSpec (baseSlot : Expr) (w : Nat) (m : String) :
    StorageLayoutMetaSpec baseSlot w m where
  zero_offset_identity := rfl
  nonzero_offset_add hw := by
    simp [rawStructMemberSlot, hw]
  rawSlot_append_invariant _ _ := rfl
  bytesSlot_append_invariant _ _ := rfl

/-! ## Layer II: 1–3 Line Projection Corollaries -/

theorem rawStructMemberSlot_zero (baseSlot : Expr) :
    rawStructMemberSlot baseSlot 0 = baseSlot :=
  (storageLayout_satisfies_metaSpec baseSlot 0 "").zero_offset_identity

theorem rawStructMemberSlot_nonzero (baseSlot : Expr) (w : Nat) (hw : w ≠ 0) :
    rawStructMemberSlot baseSlot w = .add baseSlot (.literal w) :=
  (storageLayout_satisfies_metaSpec baseSlot w "").nonzero_offset_add hw

theorem appendSPathSub_rawSlot (sid : Nat) (e : Expr) (m : String) :
    appendSPathSub (.rawSlot sid e) m = .rawSlot sid e :=
  (storageLayout_satisfies_metaSpec e sid m).rawSlot_append_invariant sid e

theorem appendSPathSub_bytesSlot (pair : String × Expr) (isStr : Bool) (m : String) :
    appendSPathSub (.bytesSlot pair isStr) m = .bytesSlot pair isStr :=
  (storageLayout_satisfies_metaSpec (.literal 0) 0 m).bytesSlot_append_invariant pair isStr

/-! ## Layer III: Concrete `by decide` Witnesses -/

theorem witness_isRawSlotPath_true :
    isRawSlotPath (.rawSlot 7 (.literal 0)) = true := by decide

theorem witness_isRawSlotPath_zero_false :
    isRawSlotPath (.zero "owner") = false := by decide

theorem witness_isBytesSlotPath_true :
    isBytesSlotPath (.bytesSlot ("data", .literal 1) true) = true := by decide

theorem witness_appendSPathSub_preserves_isRawSlotPath :
    isRawSlotPath (appendSPathSub (.rawSlot 3 (.literal 42)) "sub") = true := by decide

end Compiler.CompilationModel.SolidityImport
