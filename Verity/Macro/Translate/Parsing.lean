import Lean
import Verity.Macro.ExternalCalls
import Verity.Macro.Storage
import Verity.Macro.Types
import Verity.Macro.Syntax

namespace Verity.Macro

open Lean
open Lean.Elab
open Lean.Elab.Command

set_option hygiene false

def parseStorageField (newtypes : Array NewtypeDecl) (structDecls : Array StructDecl := #[]) (adtDecls : Array AdtDecl := #[]) (stx : Syntax) : CommandElabM StorageFieldDecl := do
  match stx with
  | `(verityStorageField| $name:ident : $ty:term := slot $slotNum:num) =>
      let parsedTy ← storageTypeFromSyntax newtypes structDecls adtDecls ty
      let adtInfo? :=
        match parsedTy with
        | .scalar (.adt adtName maxFields) => some (adtName, maxFields)
        | _ => none
      pure {
        ident := name
        name := toString name.getId
        ty := parsedTy
        slotNum := ← natFromSyntax slotNum
        adtInfo? := adtInfo?
      }
  | _ => throwErrorAt stx "invalid storage field declaration"

/-- Storage width of a scalar field that always takes part in automatic
    packing (Solidity `bool`/`uint8` are one byte, `uintN` is `N` bits). -/
private def narrowStorageWidth? : StorageType → Option Nat
  | .scalar .bool => some 8
  | .scalar .uint8 => some 8
  | .scalar .uint16 => some 16
  | .scalar (.uintN bits) => some bits
  | _ => none

/-- Width of a scalar `Address` field (160 bits). An `Address` packs only when
    it shares its anchor slot with a neighbouring narrow or `Address` field, so
    a lone `Address` keeps its full-word layout. -/
private def addressStorageWidth? : StorageType → Option Nat
  | .scalar .address => some 160
  | _ => none

/-- Fields that take part in the automatic packing cursor. -/
private def autoPackCandidate (field : StorageFieldDecl) : Bool :=
  field.packedBits.isNone && field.emitDef

/-- Whether the field at `idx` is an `Address` whose previous or next automatic
    packing candidate in the same storage space shares its anchor slot and is
    itself narrow or `Address`-typed (Solidity packs such neighbours, #3104). -/
private def addressJoinsPackedRun (fields : Array StorageFieldDecl) (idx : Nat) : Bool :=
  match fields[idx]? with
  | none => false
  | some field =>
      let packable (other : StorageFieldDecl) : Bool :=
        other.slotNum == field.slotNum &&
          ((narrowStorageWidth? other.ty).isSome || (addressStorageWidth? other.ty).isSome)
      let sameSpace := (List.range fields.size).filter fun j =>
        match fields[j]? with
        | some other => autoPackCandidate other && other.isTransient == field.isTransient
        | none => false
      match sameSpace.idxOf? idx with
      | none => false
      | some pos =>
          let neighbour (p : Option Nat) : Bool :=
            match p.bind (fun q => sameSpace[q]?) |>.bind (fun j => fields[j]?) with
            | some other => packable other
            | none => false
          neighbour (if pos == 0 then none else some (pos - 1)) || neighbour (some (pos + 1))

/-- Assign Solidity-compatible least-significant-first offsets to consecutive
    narrow declarations sharing the same explicit base-slot anchor. -/
def applyAutomaticPackedLayout (fields : Array StorageFieldDecl) : Array StorageFieldDecl := Id.run do
  let mut out := #[]
  let mut persistentCursor : Option (Nat × Nat × Nat) := none
  let mut transientCursor : Option (Nat × Nat × Nat) := none
  for (field, idx) in fields.zipIdx do
    -- Flattened struct members already carry their compatibility layout, and
    -- explicitly packed fields must retain the range written by the author.
    -- Neither kind participates in the top-level automatic packing cursor.
    if !autoPackCandidate field then
      out := out.push field
      continue
    let width? :=
      match narrowStorageWidth? field.ty with
      | some width => some width
      | none =>
          if addressJoinsPackedRun fields idx then addressStorageWidth? field.ty else none
    match width? with
    | some width =>
        let cursor := if field.isTransient then transientCursor else persistentCursor
        let sameAnchor := cursor.any (fun (anchor, _, _) => anchor == field.slotNum)
        let currentSlot := cursor.map (fun (_, current, _) => current) |>.getD field.slotNum
        let nextOffset := if sameAnchor then cursor.map (fun (_, _, off) => off) |>.getD 0 else 0
        let (resolvedSlot, bitOffset) :=
          if nextOffset + width <= 256 then
            (if sameAnchor then currentSlot else field.slotNum, nextOffset)
          else ((currentSlot + 1) % Compiler.Constants.evmModulus, 0)
        out := out.push { field with slotNum := resolvedSlot, packedBits := some (bitOffset, width) }
        let nextCursor := some (field.slotNum, resolvedSlot, bitOffset + width)
        if field.isTransient then transientCursor := nextCursor else persistentCursor := nextCursor
    | none =>
        out := out.push field
        if field.isTransient then transientCursor := none else persistentCursor := none
  return out

def parseTransientStorageItem (newtypes : Array NewtypeDecl) (structDecls : Array StructDecl := #[]) (adtDecls : Array AdtDecl := #[])
    (stx : TSyntax `verityStorageItem) : CommandElabM (Option StorageFieldDecl) := do
  match stx with
  | `(verityStorageItem| transient $name:ident : $ty:term := slot $slotNum:num) =>
      let parsedTy ← storageTypeFromSyntax newtypes structDecls adtDecls ty
      let adtInfo? :=
        match parsedTy with
        | .scalar (.adt adtName maxFields) => some (adtName, maxFields)
        | _ => none
      pure <| some {
        ident := name
        name := toString name.getId
        ty := parsedTy
        slotNum := ← natFromSyntax slotNum
        isTransient := true
        adtInfo? := adtInfo?
      }
  | _ => pure none

/-- Largest `packed(offset, width)` width whose bit slice the executable
    `Contract` accessors and the compiled Yul decode identically for a
    `StorageStruct` member of type `ty`; `none` for types that cannot be packed. -/
partial def storageStructPackedMaxWidth? : StorageType → Option Nat
  | .scalar .uint256 | .scalar (.enum _ _) | .scalar .bool => some 256
  | .scalar .uint8 => some 8
  | .scalar .uint16 => some 16
  | .scalar (.uintN bits) => some bits
  | .scalar .address => some 160
  | .scalar (.newtype _ baseType) => storageStructPackedMaxWidth? (.scalar baseType)
  | _ => none

/-- Reject an invalid `packed(offset, width)` on a `StorageStruct` member at
    elaboration time (#3103). -/
def validateStorageStructPackedMember
    (stx : Syntax) (memberName : String) (ty : StorageType) (offset width : Nat) :
    CommandElabM Unit := do
  if width == 0 then
    throwErrorAt stx s!"StorageStruct member '{memberName}' has packed width 0; packed widths must be positive"
  if offset + width > 256 then
    throwErrorAt stx s!"StorageStruct member '{memberName}' has packed({offset},{width}) past the 256-bit word; require offset + width <= 256"
  match storageStructPackedMaxWidth? ty with
  | none =>
      throwErrorAt stx s!"StorageStruct member '{memberName}' cannot be packed: only Uint256, Uint8/Uint16/UintN, Address, Bool, and enum members support packed(offset, width)"
  | some maxWidth =>
      if width > maxWidth then
        throwErrorAt stx s!"StorageStruct member '{memberName}' has packed width {width}, wider than its {maxWidth}-bit type"

def pathFieldName (parts : List String) : String :=
  String.intercalate "." parts

def pathFieldModelName (parts : List String) : String :=
  String.intercalate "_" parts

def pathFieldIdent (root : Ident) (parts : List String) : Ident :=
  mkIdentFrom root (Name.mkSimple (pathFieldModelName parts))

partial def parseStorageStructMember
    (newtypes : Array NewtypeDecl)
    (structDecls : Array StructDecl := #[])
    (adtDecls : Array AdtDecl := #[])
    (rootIdent : Ident)
    (pathPrefix : List String)
    (baseSlot : Nat)
    (stx : TSyntax `verityStorageStructMember) :
    CommandElabM (Array StorageFieldDecl × StorageAccessorTree) := do
  let leafDecl (name : Ident) (ty : Term) (wordOffset : TSyntax `num)
      (packed : Option (TSyntax `num × TSyntax `num)) := do
    let localName := toString name.getId
    let parts := pathPrefix ++ [localName]
    let parsedTy ← storageTypeFromSyntax newtypes structDecls adtDecls ty
    let packedBits ←
      match packed with
      | none => pure none
      | some (offset, width) => do
          let offsetNat ← natFromSyntax offset
          let widthNat ← natFromSyntax width
          validateStorageStructPackedMember name (pathFieldName parts) parsedTy offsetNat widthNat
          pure (some (offsetNat, widthNat))
    let slotNum := baseSlot + (← natFromSyntax wordOffset)
    let field : StorageFieldDecl := {
      ident := pathFieldIdent rootIdent parts
      name := pathFieldModelName parts
      ty := parsedTy
      slotNum := slotNum
      adtInfo? :=
        match parsedTy with
        | .scalar (.adt adtName maxFields) => some (adtName, maxFields)
        | _ => none
      packedBits := packedBits
      emitDef := false
      aliases := [pathFieldName parts]
    }
    pure (#[field], StorageAccessorTree.leaf localName parsedTy slotNum)
  match stx with
  | `(verityStorageStructMember| $name:ident : $ty:term @word $wordOffset:num) =>
      leafDecl name ty wordOffset none
  | `(verityStorageStructMember| $name:ident : $ty:term @word $wordOffset:num packed($offset:num,$width:num)) =>
      leafDecl name ty wordOffset (some (offset, width))
  | `(verityStorageStructMember| $name:ident : StorageStruct [ $[$members:verityStorageStructMember],* ] @word $wordOffset:num) =>
      let localName := toString name.getId
      let childBase := baseSlot + (← natFromSyntax wordOffset)
      let childPrefix := pathPrefix ++ [localName]
      let mut fields : Array StorageFieldDecl := #[]
      let mut children : Array StorageAccessorTree := #[]
      for member in members do
        let (memberFields, memberTree) ← parseStorageStructMember newtypes structDecls adtDecls rootIdent childPrefix childBase member
        fields := fields ++ memberFields
        children := children.push memberTree
      pure (fields, StorageAccessorTree.node localName children)
  | _ => throwErrorAt stx "invalid storage struct member declaration"

def parseStorageStructItem
    (newtypes : Array NewtypeDecl)
    (structDecls : Array StructDecl := #[])
    (adtDecls : Array AdtDecl := #[])
    (stx : TSyntax `verityStorageItem) :
    CommandElabM (Option (Array StorageFieldDecl × StorageStructAccessorDecl)) := do
  match stx with
  | `(verityStorageItem| $name:ident : StorageStruct [ $[$members:verityStorageStructMember],* ] := slot $slotNum:num) =>
      let rootName := toString name.getId
      let baseSlot ← natFromSyntax slotNum
      let mut fields : Array StorageFieldDecl := #[]
      let mut children : Array StorageAccessorTree := #[]
      for member in members do
        let (memberFields, memberTree) ← parseStorageStructMember newtypes structDecls adtDecls name [rootName] baseSlot member
        fields := fields ++ memberFields
        children := children.push memberTree
      pure (some (fields, {
        ident := name
        name := rootName
        tree := StorageAccessorTree.node rootName children
      }))
  | _ => pure none

def parseParam (newtypes : Array NewtypeDecl) (structDecls : Array StructDecl) (adtDecls : Array AdtDecl) (stx : Syntax) : CommandElabM ParamDecl := do
  match stx with
  | `(verityParam| $name:ident : $ty:term) =>
      pure {
        ident := name
        name := toString name.getId
        ty := ← valueTypeFromSyntax newtypes structDecls adtDecls ty
      }
  | _ => throwErrorAt stx "invalid parameter declaration"

def localDeclName (name : String) : String :=
  (name.splitOn ".").getLastD name

/-- Like `parseParam`, but additionally recognizes a higher-order
    function-pointer parameter type (e.g. `op : (Uint256) -> Uint256`) and
    records it as `ParamDecl.funcPtr?` instead of rejecting it (#1747).  Used
    only for regular `function` helpers; struct/ADT/event/constructor parameters
    still go through `parseParam`, which rejects function types at the boundary. -/
def parseFunctionParam (newtypes : Array NewtypeDecl) (structDecls : Array StructDecl) (adtDecls : Array AdtDecl) (stx : Syntax) : CommandElabM ParamDecl := do
  match stx with
  | `(verityParam| $name:ident : $ty:term) => do
      let (arrowArgs, arrowResult) ← collectArrowChainTypes (stripParens ty)
      if arrowArgs.isEmpty then
        pure {
          ident := name
          name := toString name.getId
          ty := ← valueTypeFromSyntax newtypes structDecls adtDecls ty
        }
      else
        -- Higher-order function-pointer parameter; validate the component types
        -- for diagnostics, then mark it for the monomorphization pre-pass.
        let paramTys ← arrowArgs.mapM (fun a =>
          valueTypeFromSyntax newtypes structDecls adtDecls (stripParens a))
        let returnTy ← valueTypeFromSyntax newtypes structDecls adtDecls arrowResult
        pure {
          ident := name
          name := toString name.getId
          ty := .unit
          funcPtr? := some { paramTys := paramTys.toArray, returnTy := returnTy }
        }
  | _ => throwErrorAt stx "invalid parameter declaration"

def parseFunctionParamWithInterfaces
    (newtypes : Array NewtypeDecl)
    (structDecls : Array StructDecl)
    (adtDecls : Array AdtDecl)
    (interfaceNames : Array String)
    (stx : Syntax) : CommandElabM ParamDecl := do
  match stx with
  | `(verityParam| $name:ident : $ty:term) =>
      match stripParens ty with
      | `(term| $interfaceIdent:ident) =>
          let interfaceName := toString interfaceIdent.getId
          if interfaceNames.contains interfaceName then
            let typeLocalNames :=
              (newtypes.map (fun decl => localDeclName decl.name)) ++
              (structDecls.map (fun decl => localDeclName decl.name)) ++
              (adtDecls.map (fun decl => localDeclName decl.name))
            if typeLocalNames.contains (localDeclName interfaceName) then
              throwErrorAt interfaceIdent
                s!"interface name '{localDeclName interfaceName}' conflicts with an existing type name"
            pure {
              ident := name
              name := toString name.getId
              ty := .address
              interfaceName? := some interfaceName
            }
          else
            parseFunctionParam newtypes structDecls adtDecls stx
      | _ => parseFunctionParam newtypes structDecls adtDecls stx
  | _ => throwErrorAt stx "invalid parameter declaration"

def parseNewtype (stx : Syntax) : CommandElabM NewtypeDecl := do
  match stx with
  | `(verityNewtype| $name:ident : $ty:term) =>
      let baseType ← valueTypeFromSyntax #[] #[] #[] ty
      -- Validate: newtypes must be based on scalar types (not arrays, tuples, or unit)
      match baseType with
      | .array _ => throwErrorAt ty "newtype base type must be a scalar type, not an array"
      | .tuple _ => throwErrorAt ty "newtype base type must be a scalar type, not a tuple"
      | .unit => throwErrorAt ty "newtype base type must be a scalar type, not Unit"
      | _ => pure ()
      pure {
        ident := name
        name := toString name.getId
        baseType := baseType
      }
  | _ => throwErrorAt stx "invalid type declaration"

def parseEnumDecl (stx : Syntax) : CommandElabM EnumDecl := do
  match stx with
  | `(verityEnumDecl| enum $name:ident { $[$members:ident],* }) =>
      if members.size > 256 then
        throwErrorAt name s!"enum '{toString name.getId}' has {members.size} members; Solidity enums support at most 256"
      else
        let names := members.map (fun m => toString m.getId)
        for member in members do
          if (names.filter (fun name => name == toString member.getId)).size > 1 then
            throwErrorAt member s!"duplicate enum member '{toString member.getId}'"
        pure { ident := name, name := toString name.getId, members }
  | _ => throwErrorAt stx "invalid enum declaration"

def parseStructDecl (newtypes : Array NewtypeDecl) (structDecls : Array StructDecl) (stx : Syntax) : CommandElabM StructDecl := do
  match stx with
  | `(verityStructDecl| struct $name:ident where $[$fields:verityParam],*) =>
      let parsedFields ← fields.mapM (parseParam newtypes structDecls #[])
      if parsedFields.isEmpty then
        throwErrorAt name s!"struct '{toString name.getId}' must have at least one field"
      let mut seenFieldNames : Array String := #[]
      for field in parsedFields do
        if seenFieldNames.contains field.name then
          throwErrorAt field.ident s!"duplicate field '{field.name}' in struct '{toString name.getId}'"
        seenFieldNames := seenFieldNames.push field.name
      pure { ident := name, name := toString name.getId, fields := parsedFields }
  | _ => throwErrorAt stx "invalid struct declaration"

/-- Parse a single ADT variant: `| Name(field1 : Type1, field2 : Type2)` or `| Name`.
    (#1727, Axis 1 Step 5a) -/
def parseAdtVariant (newtypes : Array NewtypeDecl) (stx : Syntax) : CommandElabM AdtVariantDecl := do
  match stx with
  | `(verityAdtVariant| | $name:ident ($[$params:verityParam],*)) =>
      let parsedParams ← params.mapM (parseParam newtypes #[] #[])
      pure { ident := name, name := toString name.getId, fields := parsedParams }
  | `(verityAdtVariant| | $name:ident) =>
      pure { ident := name, name := toString name.getId, fields := #[] }
  | _ => throwErrorAt stx "invalid ADT variant declaration"

/-- Parse a full ADT declaration: `Name := | Variant1(...) | Variant2(...)`.
    (#1727, Axis 1 Step 5a) -/
def parseAdtDecl (newtypes : Array NewtypeDecl) (stx : Syntax) : CommandElabM AdtDecl := do
  match stx with
  | `(verityAdtDecl| $name:ident := $[$variants:verityAdtVariant]*) =>
      let parsedVariants ← variants.mapM (parseAdtVariant newtypes)
      if parsedVariants.isEmpty then
        throwErrorAt name s!"ADT '{toString name.getId}' must have at least one variant"
      if parsedVariants.size > 256 then
        throwErrorAt name
          s!"ADT '{toString name.getId}' has {parsedVariants.size} variants, but ADT tags are encoded as Uint8 and support at most 256 variants"
      -- Validate: no duplicate variant names within this ADT
      let mut seenVariantNames : Array String := #[]
      for v in parsedVariants do
        if seenVariantNames.contains v.name then
          throwErrorAt v.ident s!"duplicate variant name '{v.name}' in ADT '{toString name.getId}'"
        seenVariantNames := seenVariantNames.push v.name
      pure { ident := name, name := toString name.getId, variants := parsedVariants }
  | _ => throwErrorAt stx "invalid ADT declaration"

def parseError (newtypes : Array NewtypeDecl) (structDecls : Array StructDecl) (adtDecls : Array AdtDecl) (stx : Syntax) : CommandElabM ErrorDecl := do
  match stx with
  | `(verityError| error $name:ident ($[$params:term],*)) =>
      pure {
        ident := name
        name := toString name.getId
        params := ← params.mapM (valueTypeFromSyntax newtypes structDecls adtDecls)
      }
  | _ => throwErrorAt stx "invalid custom error declaration"

def parseEventParam
    (newtypes : Array NewtypeDecl)
    (structDecls : Array StructDecl)
    (adtDecls : Array AdtDecl)
    (stx : Syntax) : CommandElabM EventParamDecl := do
  match stx with
  | `(verityEventParam| $name:ident : $ty:term) =>
      pure {
        ident := name
        name := toString name.getId
        ty := ← valueTypeFromSyntax newtypes structDecls adtDecls ty
        isIndexed := false
      }
  | `(verityEventParam| @indexed $name:ident : $ty:term) =>
      pure {
        ident := name
        name := toString name.getId
        ty := ← valueTypeFromSyntax newtypes structDecls adtDecls ty
        isIndexed := true
      }
  | _ => throwErrorAt stx "invalid event parameter declaration"

def parseEvent
    (newtypes : Array NewtypeDecl)
    (structDecls : Array StructDecl)
    (adtDecls : Array AdtDecl)
    (stx : Syntax) : CommandElabM EventDecl := do
  match stx with
  | `(verityEvent| event $name:ident ($[$params:verityEventParam],*)) =>
      pure {
        ident := name
        name := toString name.getId
        params := ← params.mapM (parseEventParam newtypes structDecls adtDecls)
      }
  | _ => throwErrorAt stx "invalid event declaration"

def parseConstant (newtypes : Array NewtypeDecl) (stx : Syntax) : CommandElabM ConstantDecl := do
  match stx with
  | `(verityConstant| $name:ident : $ty:term := $body:term) =>
      pure {
        ident := name
        name := toString name.getId
        ty := ← valueTypeFromSyntax newtypes #[] #[] ty
        body := body
      }
  | _ => throwErrorAt stx "invalid constant declaration"

def parseImmutable (newtypes : Array NewtypeDecl) (stx : Syntax) : CommandElabM ImmutableDecl := do
  match stx with
  | `(verityImmutable| $name:ident : $ty:term := $body:term) =>
      pure {
        ident := name
        name := toString name.getId
        ty := ← valueTypeFromSyntax newtypes #[] #[] ty
        body := body
      }
  | _ => throwErrorAt stx "invalid immutable declaration"

def parseProofStatusIdent (stx : Syntax) : CommandElabM Compiler.ProofStatus := do
  match stx with
  | .ident _ raw _ _ =>
      match raw.toString with
      | "proved" => pure .proved
      | "assumed" => pure .assumed
      | "unchecked" => pure .unchecked
      | other =>
          throwErrorAt stx s!"unsupported proof status '{other}'; expected proved, assumed, or unchecked"
  | _ => throwErrorAt stx "expected proof status identifier"

def parseLocalObligation (stx : Syntax) : CommandElabM LocalObligationDecl := do
  match stx with
  | `(verityLocalObligation| $name:ident := $status:ident $obligation:str) =>
      pure {
        ident := name
        name := toString name.getId
        obligation := obligation.getString
        proofStatus := ← parseProofStatusIdent status
      }
  | _ => throwErrorAt stx "invalid local obligation declaration"

structure ParsedMutability where
  isPayable : Bool := false
  isView : Bool := false
  isPure : Bool := false
  isInternal : Bool := false
  noExternalCalls : Bool := false
  allowPostInteractionWrites : Bool := false
  nonReentrantLock : Option Ident := none
  ceiSafe : Bool := false
  reentrancyTrusted : Bool := false

def parseMutabilityModifiers
    (mods : Array (TSyntax `verityMutability))
    (stx : Syntax) : CommandElabM ParsedMutability := do
  let mut result : ParsedMutability := {}
  for mod in mods do
    match mod with
    | `(verityMutability| payable) =>
        if result.isPayable then
          throwErrorAt mod "duplicate 'payable' modifier"
        result := { result with isPayable := true }
    | `(verityMutability| view) =>
        if result.isView then
          throwErrorAt mod "duplicate 'view' modifier"
        result := { result with isView := true }
    | `(verityMutability| internal) =>
        if result.isInternal then
          throwErrorAt mod "duplicate 'internal' modifier"
        result := { result with isInternal := true }
    | `(verityMutability| no_external_calls) =>
        if result.noExternalCalls then
          throwErrorAt mod "duplicate 'no_external_calls' modifier"
        result := { result with noExternalCalls := true }
    | `(verityMutability| allow_post_interaction_writes) =>
        if result.allowPostInteractionWrites then
          throwErrorAt mod "duplicate 'allow_post_interaction_writes' modifier"
        result := { result with allowPostInteractionWrites := true }
    | `(verityMutability| nonreentrant($field:ident)) =>
        if result.nonReentrantLock.isSome then
          throwErrorAt mod "duplicate 'nonreentrant' modifier"
        result := { result with nonReentrantLock := some field }
    | `(verityMutability| cei_safe) =>
        if result.ceiSafe then
          throwErrorAt mod "duplicate 'cei_safe' modifier"
        result := { result with ceiSafe := true }
    | `(verityMutability| reentrancy_trusted) =>
        if result.reentrancyTrusted then
          throwErrorAt mod "duplicate 'reentrancy_trusted' modifier"
        result := { result with reentrancyTrusted := true }
    | _ => throwErrorAt stx "invalid function mutability modifier"
  pure result

def parseModifies (stx : TSyntax `verityModifies) : CommandElabM (Array Ident) := do
  match stx with
  | `(verityModifies| modifies($[$fields:ident],*)) =>
      let result := fields
      -- Check for duplicates
      let mut seen : Array String := #[]
      for f in result do
        let s := toString f.getId
        if seen.contains s then
          throwErrorAt f s!"duplicate field '{s}' in modifies annotation"
        seen := seen.push s
      pure result
  | _ => throwErrorAt stx "invalid modifies annotation"

def parseInitGuard (stx : TSyntax `verityInitGuard) : CommandElabM InitGuardDecl := do
  match stx with
  | `(verityInitGuard| initializer($field:ident)) =>
      pure (.initializer field (toString field.getId))
  | `(verityInitGuard| reinitializer($field:ident, $version:num)) => do
      let versionNat ← natFromSyntax version
      if versionNat == 0 then
        throwErrorAt version "reinitializer version must be greater than 0"
      pure (.reinitializer field (toString field.getId) versionNat)
  | _ => throwErrorAt stx "invalid initializer guard"

def parseLocalObligations
    (stx : TSyntax `verityLocalObligations) : CommandElabM (Array LocalObligationDecl) := do
  match stx with
  | `(verityLocalObligations| local_obligations [ $[$obligations:verityLocalObligation],* ]) =>
      obligations.mapM parseLocalObligation
  | _ => throwErrorAt stx "invalid local obligations declaration"

def hiddenEntrypointIdent (name : String) : Ident :=
  mkIdent (Name.mkSimple s!"__verity_{name}")

def modifierInternalName (name : String) : String :=
  s!"__modifier_{name}"

/-- `reentrancy_trusted` / `nonreentrant(<lock>)` on a special entrypoint, as the
    `(reentrancyTrusted, nonReentrantLock)` pair of `FunctionDecl`. -/
def parseReentrancyDisposition :
    Option (TSyntax `verityReentrancyDisposition) → CommandElabM (Bool × Option Ident)
  | none => pure (false, none)
  | some disp =>
      match disp with
      | `(verityReentrancyDisposition| reentrancy_trusted) => pure (true, none)
      | `(verityReentrancyDisposition| nonreentrant($field:ident)) => pure (false, some field)
      | _ => throwErrorAt disp "invalid reentrancy disposition"

/-- `receive`/`fallback [payable] [reentrancy_trusted | nonreentrant(lock)] [local_obligations …] := body`. -/
def specialEntrypointDecl (name : String) (isPayable : Bool)
    (disposition? : Option (TSyntax `verityReentrancyDisposition))
    (localObligations? : Option (TSyntax `verityLocalObligations))
    (body : Term) : CommandElabM FunctionDecl := do
  let (reentrancyTrusted, nonReentrantLock) ← parseReentrancyDisposition disposition?
  let parsedLocalObligations ←
    match localObligations? with
    | some obligations => parseLocalObligations obligations
    | none => pure #[]
  pure {
    ident := hiddenEntrypointIdent name
    name := name
    params := #[]
    returnTy := .unit
    isPayable := isPayable
    nonReentrantLock := nonReentrantLock
    reentrancyTrusted := reentrancyTrusted
    localObligations := parsedLocalObligations
    body := body
  }

def parseSpecialEntrypoint (stx : Syntax) : CommandElabM FunctionDecl := do
  match stx with
  | `(veritySpecialEntrypoint| receive $[$disposition?:verityReentrancyDisposition]? $[$localObligations?:verityLocalObligations]? := $body:term) =>
      specialEntrypointDecl "receive" true disposition? localObligations? body
  | `(veritySpecialEntrypoint| fallback $[$disposition?:verityReentrancyDisposition]? $[$localObligations?:verityLocalObligations]? := $body:term) =>
      specialEntrypointDecl "fallback" false disposition? localObligations? body
  | `(veritySpecialEntrypoint| fallback payable $[$disposition?:verityReentrancyDisposition]? $[$localObligations?:verityLocalObligations]? := $body:term) =>
      specialEntrypointDecl "fallback" true disposition? localObligations? body
  | _ => throwErrorAt stx "invalid special entrypoint declaration"

def parseModifier (stx : Syntax) : CommandElabM ModifierDecl := do
  match stx with
  | `(verityModifier| modifier $name:ident := $body:term) =>
      pure { ident := name, name := toString name.getId, body := body }
  | _ => throwErrorAt stx "invalid modifier declaration"

def parseModifierUse (stx : TSyntax `verityModifierUse) : CommandElabM (Array Ident) := do
  match stx with
  | `(verityModifierUse| with $[$names:ident],*) => pure names
  | _ => throwErrorAt stx "invalid modifier use"

def parseFunction (newtypes : Array NewtypeDecl) (structDecls : Array StructDecl := #[]) (adtDecls : Array AdtDecl := #[]) (interfaceNames : Array String := #[]) (stx : Syntax) : CommandElabM FunctionDecl := do
  match stx with
  | `(verityFunction| function $[$modsBefore:verityMutability]* $[$pureMod?:pureMutabilityMarker]? $[$modsAfter:verityMutability]* $[$dispatch:verityDispatch]* $name:ident ($[$params:verityParam],*) $[$guard?:verityInitGuard]? $[$modifierUse?:verityModifierUse]? $[$requiresRoleClause?:verityRequiresRole]? $[$modifiesClause?:verityModifies]? $[$localObligations?:verityLocalObligations]? : $retTy:term := $body:term) => do
      let mut_ ← parseMutabilityModifiers (modsBefore ++ modsAfter) stx
      let mut_ := { mut_ with isPure := pureMod?.isSome }
      let parsedParams ← params.mapM (parseFunctionParamWithInterfaces newtypes structDecls adtDecls interfaceNames)
      let parsedReturnTy ← valueTypeFromSyntax newtypes structDecls adtDecls retTy
      let parsedGuard? ←
        match guard? with
        | some guard => pure (some (← parseInitGuard guard))
        | none => pure none
      let parsedRequiresRole ←
        match requiresRoleClause? with
        | some roleClause =>
            match roleClause with
            | `(verityRequiresRole| requires($roleField:ident)) => pure (some roleField)
            | _ => throwErrorAt roleClause "invalid requires annotation"
        | none => pure none
      let parsedModifies ←
        match modifiesClause? with
        | some modClause => parseModifies modClause
        | none => pure #[]
      let parsedModifiers ←
        match modifierUse? with
        | some modUse => parseModifierUse modUse
        | none => pure #[]
      let parsedLocalObligations ←
        match localObligations? with
        | some obligations => parseLocalObligations obligations
        | none => pure #[]
      let isVirtual := dispatch.any fun d =>
        match d with
        | `(verityDispatch| virtual) => true
        | _ => false
      let isOverride := dispatch.any fun d =>
        match d with
        | `(verityDispatch| override) => true
        | _ => false
      let virtualCount := dispatch.countP fun d =>
        match d with
        | `(verityDispatch| virtual) => true
        | _ => false
      let overrideCount := dispatch.countP fun d =>
        match d with
        | `(verityDispatch| override) => true
        | _ => false
      if virtualCount > 1 || overrideCount > 1 then
        throwErrorAt name s!"function '{toString name.getId}' has a duplicate dispatch annotation"
      pure {
        ident := name
        name := toString name.getId
        params := parsedParams
        returnTy := parsedReturnTy
        isPayable := mut_.isPayable
        isView := mut_.isView
        isPure := mut_.isPure
        isInternal := mut_.isInternal
        noExternalCalls := mut_.noExternalCalls
        allowPostInteractionWrites := mut_.allowPostInteractionWrites
        nonReentrantLock := mut_.nonReentrantLock
        ceiSafe := mut_.ceiSafe
        reentrancyTrusted := mut_.reentrancyTrusted
        requiresRole := parsedRequiresRole
        initGuard? := parsedGuard?
        modifies := parsedModifies
        localObligations := parsedLocalObligations
        modifiers := parsedModifiers
        isVirtual := isVirtual
        isOverride := isOverride
        body := body
      }
  | _ => throwErrorAt stx "invalid function declaration"

private def constructorInits (parents : Array Ident) (argsArr : Array (Array Term)) :
    Array (Ident × Array Term) :=
  parents.zip argsArr

private def firstInit (inits : Array (Ident × Array Term)) :
    Option Ident × Array Term :=
  match inits[0]? with
  | some (name, args) => (some name, args)
  | none => (none, #[])

def parseConstructor (newtypes : Array NewtypeDecl) (structDecls : Array StructDecl := #[]) (adtDecls : Array AdtDecl := #[]) (stx : Syntax) : CommandElabM ConstructorDecl := do
  match stx with
  | `(verityConstructor| constructor ($[$params:verityParam],*) payable $[$parent:ident($[$args:term],*)]* local_obligations [ $[$obligations:verityLocalObligation],* ] := $body:term) =>
      let inits := constructorInits parent args
      let (parentName?, parentArgs) := firstInit inits
      pure {
        params := ← params.mapM (parseParam newtypes structDecls adtDecls)
        isPayable := true
        localObligations := ← obligations.mapM parseLocalObligation
        parentName? := parentName?
        parentArgs := parentArgs
        mixinInits := inits
        body := body
      }
  | `(verityConstructor| constructor ($[$params:verityParam],*) payable $[$parent:ident($[$args:term],*)]* := $body:term) =>
      let inits := constructorInits parent args
      let (parentName?, parentArgs) := firstInit inits
      pure {
        params := ← params.mapM (parseParam newtypes structDecls adtDecls)
        isPayable := true
        parentName? := parentName?
        parentArgs := parentArgs
        mixinInits := inits
        body := body
      }
  | `(verityConstructor| constructor ($[$params:verityParam],*) $[$parent:ident($[$args:term],*)]* local_obligations [ $[$obligations:verityLocalObligation],* ] := $body:term) =>
      let inits := constructorInits parent args
      let (parentName?, parentArgs) := firstInit inits
      pure {
        params := ← params.mapM (parseParam newtypes structDecls adtDecls)
        localObligations := ← obligations.mapM parseLocalObligation
        parentName? := parentName?
        parentArgs := parentArgs
        mixinInits := inits
        body := body
      }
  | `(verityConstructor| constructor ($[$params:verityParam],*) $[$parent:ident($[$args:term],*)]* := $body:term) =>
      let inits := constructorInits parent args
      let (parentName?, parentArgs) := firstInit inits
      pure {
        params := ← params.mapM (parseParam newtypes structDecls adtDecls)
        parentName? := parentName?
        parentArgs := parentArgs
        mixinInits := inits
        body := body
      }
  | `(verityConstructor| constructor payable $[$parent:ident($[$args:term],*)]* local_obligations [ $[$obligations:verityLocalObligation],* ] := $body:term) =>
      let inits := constructorInits parent args
      let (parentName?, parentArgs) := firstInit inits
      pure {
        params := #[]
        isPayable := true
        localObligations := ← obligations.mapM parseLocalObligation
        parentName? := parentName?
        parentArgs := parentArgs
        mixinInits := inits
        body := body
      }
  | `(verityConstructor| constructor payable $[$parent:ident($[$args:term],*)]* := $body:term) =>
      let inits := constructorInits parent args
      let (parentName?, parentArgs) := firstInit inits
      pure {
        params := #[]
        isPayable := true
        parentName? := parentName?
        parentArgs := parentArgs
        mixinInits := inits
        body := body
      }
  | `(verityConstructor| constructor $[$parent:ident($[$args:term],*)]* local_obligations [ $[$obligations:verityLocalObligation],* ] := $body:term) =>
      let inits := constructorInits parent args
      let (parentName?, parentArgs) := firstInit inits
      pure {
        params := #[]
        localObligations := ← obligations.mapM parseLocalObligation
        parentName? := parentName?
        parentArgs := parentArgs
        mixinInits := inits
        body := body
      }
  | `(verityConstructor| constructor $[$parent:ident($[$args:term],*)]* := $body:term) =>
      let inits := constructorInits parent args
      let (parentName?, parentArgs) := firstInit inits
      pure {
        params := #[]
        parentName? := parentName?
        parentArgs := parentArgs
        mixinInits := inits
        body := body
      }
  | _ => throwErrorAt stx "invalid constructor declaration"


end Verity.Macro
