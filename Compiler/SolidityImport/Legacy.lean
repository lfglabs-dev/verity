import Compiler.SolidityImport.ExprHelpers

/-! Conservative admission for the initial Solidity 0.7.6 scalar slice.
The existing lowering remains responsible for admitting individual constructs.
This additional boundary prevents newer failure, ABI, and conversion semantics
from being silently applied to a legacy declaration. -/

open Lean
namespace Compiler.CompilationModel.SolidityImport

/-- Admitted scalar Solidity type strings in the conservative 0.7.6 slice. -/
private def isLegacyScalarType (ty : String) : Bool :=
  ty == "bool" || ty == "address" || ty == "address payable" || ty == "bytes32" ||
    (bitsOf ty).any fun n => 0 < n && n ≤ 256 && n % 8 == 0 && ty == s!"uint{n}"

/-- Read a non-negative `referencedDeclaration` AST id from a node. -/
private def legacyRefNat? (node : Json) : Option Nat :=
  (field? node "referencedDeclaration").bind (·.getNat?.toOption)

/-- Admitted elementary mapping-key `typeName` in the conservative 0.7.6 slice. -/
private def isLegacyMappingKeyNode (keyType : Json) : Bool :=
  (do
    guard (optStr keyType "nodeType" == some "ElementaryTypeName")
    let keyTy ← (field? keyType "typeDescriptions").bind (optStr · "typeString")
    return keyTy != "address payable" && isLegacyScalarType keyTy : Option Bool).getD false

/-- Admitted scalar struct member declaration in the conservative 0.7.6 slice. -/
private def isLegacyScalarMember (member : Json) : Bool :=
  (do
    guard (optStr member "nodeType" == some "VariableDeclaration")
    let typeName ← field? member "typeName"
    guard (optStr typeName "nodeType" == some "ElementaryTypeName")
    let ty ← (field? member "typeDescriptions").bind (optStr · "typeString")
    let tnTy ← (field? typeName "typeDescriptions").bind (optStr · "typeString")
    guard (ty == tnTy && isLegacyScalarType ty)
    return true : Option Bool).getD false

/-- Peel `depth` admitted `Mapping` layers down to a referenced `struct` `UserDefinedTypeName`. -/
private def peelLegacyStructTypeName (typeName : Json) : Nat → Option (Nat × String)
  | 0 => do
      guard (optStr typeName "nodeType" == some "UserDefinedTypeName")
      let structId ← (field? typeName "referencedDeclaration").bind (·.getNat?.toOption)
      let leafTy ← (field? typeName "typeDescriptions").bind (optStr · "typeString")
      guard (leafTy.startsWith "struct " && !leafTy.contains '[')
      some (structId, leafTy)
  | d + 1 => do
      guard (optStr typeName "nodeType" == some "Mapping")
      let keyType ← field? typeName "keyType"
      guard (isLegacyMappingKeyNode keyType)
      peelLegacyStructTypeName (← field? typeName "valueType") d

/-- Resolve a mutable storage state variable holding a struct (or `depth`-key mapping to one). -/
private def legacyStructStateVar? (decl : Json) (depth : Nat) (env : Env) :
    Option (Json × String) := do
  guard (optStr decl "nodeType" == some "VariableDeclaration")
  guard ((field? decl "stateVariable").bind (·.getBool?.toOption) == some true)
  guard ((field? decl "constant").bind (·.getBool?.toOption) != some true)
  guard (optStr decl "mutability" == some "mutable")
  guard (optStr decl "storageLocation" == some "default")
  guard ((field? decl "value").all (·.isNull))
  let (structId, leafTy) ← peelLegacyStructTypeName (← field? decl "typeName") depth
  let structDecl ← env.structs.find? structId
  guard (optStr structDecl "nodeType" == some "StructDefinition")
  let declTy ← (field? decl "typeDescriptions").bind (optStr · "typeString")
  guard (if depth == 0 then declTy == leafTy else declTy.startsWith "mapping(")
  some (structDecl, leafTy)

/-- Recognize a direct scalar member access (read or non-tuple write target) on a state-variable
storage struct or 1- or 2-key mapping to one (`s.f`, `m[k].f`, `g[k1][k2].f`) by AST declaration
IDs, returning the index expressions so the caller still validates them. Whole structs, storage
pointers, nested paths and arrays return `none`. -/
private def legacyScalarStorageMemberIndexes? (node : Json) (env : Env) : Option (Array Json) := do
  guard (optStr node "nodeType" == some "MemberAccess")
  let base ← field? node "expression"
  let mut cur := base
  let mut indexes : Array Json := #[]
  for _ in [0:2] do
    if optStr cur "nodeType" == some "IndexAccess" then
      let idx ← (field? cur "indexExpression").filter (!·.isNull)
      indexes := #[idx] ++ indexes
      cur ← field? cur "baseExpression"
  guard (optStr cur "nodeType" == some "Identifier")
  let rootId ← (field? cur "referencedDeclaration").bind (·.getNat?.toOption)
  let root ← env.stateVars.find? rootId
  let (structDecl, leafTy) ← legacyStructStateVar? root indexes.size env
  let baseTy ← (field? base "typeDescriptions").bind (optStr · "typeString")
  guard (baseTy == leafTy ++ " storage ref")
  let members ← (field? structDecl "members").bind (·.getArr?.toOption)
  let memberId ← (field? node "referencedDeclaration").bind (·.getNat?.toOption)
  let member ← members.find? fun m =>
    (field? m "id").bind (·.getNat?.toOption) == some memberId
  guard (optStr member "name" == optStr node "memberName")
  let ty ← (field? member "typeDescriptions").bind (optStr · "typeString")
  guard ((field? node "typeDescriptions").bind (optStr · "typeString") == some ty)
  guard (isLegacyScalarMember member)
  some indexes

/-- Recognize a public auto-generated getter for a storage struct (or 1- or 2-key mapping to one)
whose keys and members are all admitted legacy scalars. -/
private def legacyPublicStructGetter (decl : Json) (env : Env) : Bool :=
  (do
    let id ← (field? decl "id").bind (·.getNat?.toOption)
    guard (env.stateVars.contains id)
    guard (optStr decl "visibility" == some "public")
    let (structDecl, _) ←
      legacyStructStateVar? decl 0 env <|>
      legacyStructStateVar? decl 1 env <|>
      legacyStructStateVar? decl 2 env
    let members ← (field? structDecl "members").bind (·.getArr?.toOption)
    guard (!members.isEmpty && members.all isLegacyScalarMember)
    return true : Option Bool).getD false

/-- Yul AST node types admitted in Solidity 0.7.6 inline assembly.
`YulFunctionDefinition` and `YulLeave` stay excluded because in 0.7.6 / Istanbul
post-Istanbul builtins (`tload`, `tstore`, `mcopy`, `clz`, ...) are ordinary
identifiers, so a user-defined Yul function could shadow a builtin that the
shared lowering matches before user-defined calls. -/
private def legacyYulNodeTypes : Array String := #[
  "YulBlock", "YulAssignment", "YulVariableDeclaration", "YulExpressionStatement",
  "YulFunctionCall", "YulIdentifier", "YulLiteral", "YulTypedName",
  "YulIf", "YulSwitch", "YulCase", "YulForLoop", "YulBreak", "YulContinue"
]

/-- Read-only Istanbul-or-earlier Yul builtins accepted by the shared lowering.
Post-Istanbul builtins (`basefee`, `prevrandao`, `push0`, `tload`, `tstore`,
`mcopy`, `blobhash`, `blobbasefee`, `clz`), `mstore8`, state-modifying
and external-call builtins (`sstore`, `call`, `staticcall`, `delegatecall`,
`create2`, `gas`, `returndatasize`, `returndatacopy`, `extcodecopy`), raw exits
(`return`, `revert`), and unmodeled legacy context reads (`selfbalance`,
`origin`, `callvalue`) stay excluded until separately evidenced. -/
private def legacyIstanbulYulBuiltins : Array String := #[
  "add", "sub", "mul", "div", "sdiv", "mod", "smod", "addmod", "mulmod", "exp", "signextend",
  "lt", "gt", "slt", "sgt", "eq", "iszero", "and", "or", "xor", "not", "byte", "shl", "shr", "sar",
  "keccak256", "mload", "mstore", "sload",
  "address", "caller", "calldataload", "calldatasize", "calldatacopy",
  "extcodesize", "timestamp", "number", "chainid"
]

private partial def validateLegacyYul (node : Json) : M Unit := do
  match node with
  | .arr children => children.forM validateLegacyYul
  | .obj fields =>
    if let some kind := optStr node "nodeType" then
      unless legacyYulNodeTypes.contains kind do
        failAt node s!"Solidity 0.7.6 inline assembly does not support {kind}"
      if kind == "YulFunctionCall" then
        let callee ← mField node "functionName"
        unless optStr callee "nodeType" == some "YulIdentifier" do
          failAt callee "Solidity 0.7.6 inline assembly requires a named Yul builtin call"
        let fname ← mStr (← mField callee "name")
        unless legacyIstanbulYulBuiltins.contains fname do
          failAt node s!"Solidity 0.7.6 inline assembly does not support Yul builtin {fname}"
        if fname == "keccak256" && (← get).optimizerEnabled then
          failAt node "Solidity 0.7.6 optimized inline assembly does not support keccak256"
    for (_, child) in fields do
      validateLegacyYul child
  | _ => pure ()

/-- Every `externalReferences` `declaration` id inside any `InlineAssembly` below `node`. -/
private partial def inlineAssemblyDeclRefs (node : Json) : Array Nat :=
  match node with
  | .arr children => children.foldl (fun acc c => acc ++ inlineAssemblyDeclRefs c) #[]
  | .obj fields =>
    let own := if optStr node "nodeType" == some "InlineAssembly" then
      match (field? node "externalReferences").bind (·.getArr?.toOption) with
      | some refs => refs.filterMap fun r => (field? r "declaration").bind (·.getNat?.toOption)
      | none => #[]
    else #[]
    fields.foldl (fun acc _ v => acc ++ inlineAssemblyDeclRefs v) own
  | _ => #[]

private def nodeTypeStr (node : Json) : String :=
  (field? node "typeDescriptions").bind (optStr · "typeString") |>.getD ""

/-- Resolve a `StructDefinition` by AST id and confirm every field is an admitted 0.7.6 scalar. -/
private def isLegacyMemoryScalarStruct (structId : Nat) (env : Env) : Bool :=
  (do
    let decl ← env.structs.find? structId
    guard (optStr decl "nodeType" == some "StructDefinition")
    let members ← (field? decl "members").bind (·.getArr?.toOption)
    guard (!members.isEmpty)
    guard (members.all isLegacyScalarMember)
    return true : Option Bool).getD false

/-- Extract the declaration id from a solc `t_struct$_<Name>_$<id>_memory_ptr` identifier. -/
private def legacyMemoryStructId? (node : Json) : Option Nat := do
  let tid ← (field? node "typeDescriptions").bind (optStr · "typeIdentifier")
  guard (tid.startsWith "t_struct$_" && tid.endsWith "_memory_ptr")
  let stem := (tid.dropEnd 11).toString
  let seg ← (stem.splitOn "_$").getLast?
  guard (!seg.isEmpty && seg.all Char.isDigit)
  seg.toNat?

/-- Confirm a callee is a resolved internal or private `FunctionDefinition` (never `abi.*`,
an external call, or a public/external library call). -/
private def isLegacyInternalFnCallee (callee : Json) (env : Env) : Bool :=
  (do
    let kind ← optStr callee "nodeType"
    guard (kind == "Identifier" || kind == "MemberAccess")
    let fn ← env.funs.find? (← legacyRefNat? callee)
    guard (optStr fn "nodeType" == some "FunctionDefinition")
    return #[some "internal", some "private"].contains (optStr fn "visibility")
      : Option Bool).getD false

/-- Whether `node` (with `ty.startsWith "struct "`) is an admitted 0.7.6 flat memory struct
declaration, its `typeName`, constructor call, identifier, parenthesized expression, or
internal/private helper return. Storage/calldata structs, whole-struct assignments, arrays,
and structs containing non-scalar fields return `false`. -/
private def isLegacyMemoryStructUse (kind ty : String) (node : Json)
    (allowStructTypeName : Bool) (env : Env) : Bool :=
  if ty.contains '[' then false
  else match kind with
  | "UserDefinedTypeName" =>
      allowStructTypeName && (legacyRefNat? node).any (isLegacyMemoryScalarStruct · env)
  | "VariableDeclaration" =>
      (do
        guard (optStr node "storageLocation" == some "memory")
        guard ((field? node "stateVariable").bind (·.getBool?.toOption) != some true)
        guard ((field? node "constant").bind (·.getBool?.toOption) != some true)
        let typeName ← field? node "typeName"
        guard (optStr typeName "nodeType" == some "UserDefinedTypeName")
        guard (nodeTypeStr typeName == ty)
        let sid ← legacyRefNat? typeName
        guard (legacyMemoryStructId? node == some sid)
        return isLegacyMemoryScalarStruct sid env : Option Bool).getD false
  | "Identifier" =>
      ty.endsWith " memory" &&
        ((legacyRefNat? node).any fun id =>
          !env.stateVars.contains id && !env.numericConstants.contains id) &&
        (legacyMemoryStructId? node).any (isLegacyMemoryScalarStruct · env)
  | "FunctionCall" =>
      ty.endsWith " memory" &&
        (legacyMemoryStructId? node).any fun sid =>
          isLegacyMemoryScalarStruct sid env &&
            if optStr node "kind" == some "structConstructorCall" then
              (field? node "expression").any fun callee =>
                #[some "Identifier", some "MemberAccess"].contains (optStr callee "nodeType") &&
                  legacyRefNat? callee == some sid
            else if optStr node "kind" == some "functionCall" then
              (field? node "expression").any (isLegacyInternalFnCallee · env)
            else false
  | "TupleExpression" =>
      ty.endsWith " memory" && (field? node "isInlineArray") != some (.bool true) &&
        ((field? node "components").bind (·.getArr?.toOption)).any (·.size == 1) &&
        (legacyMemoryStructId? node).any (isLegacyMemoryScalarStruct · env)
  | _ => false

/-- Strip up to `fuel` layers of single-element parenthesized `TupleExpression`s. -/
private def unwrapLegacyParens : Nat → Json → Json
  | 0, node => node
  | fuel + 1, node =>
      if optStr node "nodeType" == some "TupleExpression" &&
          (field? node "isInlineArray") != some (.bool true) then
        match (field? node "components").bind (·.getArr?.toOption) with
        | some #[inner] => if inner.isNull then node else unwrapLegacyParens fuel inner
        | _ => node
      else node

/-- Whether a `UnaryOperation` targets a memory struct or direct member of one. -/
private def isLegacyStructDeleteTarget (node : Json) : Bool :=
  (field? node "subExpression").any fun raw =>
    let isMem (n : Json) := let t := nodeTypeStr n; t.startsWith "struct " && t.endsWith " memory"
    let sub := unwrapLegacyParens 32 raw
    isMem sub || (optStr sub "nodeType" == some "MemberAccess" &&
      (field? sub "expression").any (isMem ∘ unwrapLegacyParens 32))

/-- True when `node` calls Solidity's builtin `type(...)` meta-type operator (`-27`). -/
private def isTypeBuiltinCall (node : Json) : Bool :=
  optStr node "nodeType" == some "FunctionCall" &&
    optStr node "kind" == some "functionCall" &&
    match field? node "expression" with
    | some callee =>
        optStr callee "nodeType" == some "Identifier" &&
          optStr callee "name" == some "type" &&
          (field? callee "referencedDeclaration").bind (·.getInt?.toOption) == some (-27)
    | none => false

/-- True when `call` takes one unsigned elementary type (`uint`, `uint8`..`uint256`). -/
private def isUnsignedTypeArg (call : Json) : Bool :=
  match (field? call "arguments").bind (·.getArr?.toOption) with
  | some #[arg] =>
      optStr arg "nodeType" == some "ElementaryTypeNameExpression" &&
        match (field? arg "typeName").bind (optStr · "name") with
        | some name =>
            name.startsWith "uint" &&
              (bitsOf name).any fun bits =>
                8 ≤ bits && bits ≤ 256 && bits % 8 == 0 &&
                  (name == "uint" || name == s!"uint{bits}")
        | none => false
  | _ => false

private partial def validateLegacySyntax (node : Json) (inWriteTarget : Bool := false)
    (inTupleWrite : Bool := false) (readOnly : Bool := false)
    (allowStructTypeName : Bool := false) : M Unit := do
  match node with
  | .arr children =>
      children.forM (validateLegacySyntax · (inWriteTarget := inWriteTarget)
        (inTupleWrite := inTupleWrite) (readOnly := readOnly) (allowStructTypeName := false))
  | .obj fields =>
    let mut childReadOnly := readOnly
    if let some kind := optStr node "nodeType" then
      unless #["FunctionDefinition", "ParameterList", "VariableDeclaration", "Block",
          "ExpressionStatement", "VariableDeclarationStatement", "IfStatement", "Return",
          "BinaryOperation", "UnaryOperation", "Assignment", "Identifier", "Literal", "Conditional",
          "ElementaryTypeName", "ElementaryTypeNameExpression", "FunctionCall",
          "MemberAccess", "IndexAccess", "Mapping", "TupleExpression",
          "UserDefinedTypeName", "OverrideSpecifier", "StructuredDocumentation",
          "EmitStatement", "EventDefinition", "ModifierDefinition",
          "ModifierInvocation", "PlaceholderStatement", "InlineAssembly"].contains kind do
        failAt node s!"Solidity 0.7.6 scalar slice does not support {kind}"
      if kind == "InlineAssembly" then
        unless optStr node "evmVersion" == some "istanbul" do
          failAt node "Solidity 0.7.6 inline assembly requires evmVersion istanbul"
        validateLegacyYul (← mField node "AST")
        unless readOnly do
          failAt node "Solidity 0.7.6 inline assembly requires a read-only function"
        return ()
      let ty := nodeTypeStr node
      let env ← get
      if kind == "FunctionDefinition" then
        -- Nonpayable functions may write storage and emit; value transfer is not admitted.
        let mutability := optStr node "stateMutability"
        unless #[some "pure", some "view", some "nonpayable"].contains mutability do
          failAt node "Solidity 0.7.6 scalar slice does not admit payable functions"
        childReadOnly := #[some "pure", some "view"].contains mutability
        for ret in (← mArr (← mField (← mField node "returnParameters") "parameters")) do
          if nodeTypeStr ret == "bytes" then
            failAt ret "Solidity 0.7.6 dynamic bytes returns are outside the decoding slice"
        unless #[some "internal", some "private"].contains (optStr node "visibility") do
          for param in (← mArr (← mField (← mField node "parameters") "parameters")) do
            let pTy := nodeTypeStr param
            if pTy.startsWith "struct " then
              failAt param
                s!"Solidity 0.7.6 scalar slice does not support type {pTy} in public/external ABI"
          for ret in (← mArr (← mField (← mField node "returnParameters") "parameters")) do
            let rTy := nodeTypeStr ret
            if rTy.startsWith "struct " then
              failAt ret
                s!"Solidity 0.7.6 scalar slice does not support type {rTy} in public/external ABI"
      if kind == "EventDefinition" then
        for p in (← mArr (← mField (← mField node "parameters") "parameters")) do
          if nodeTypeStr p == "bytes" then
            failAt p "Solidity 0.7.6 scalar slice does not support type bytes"
      if kind == "MemberAccess" then
        let mut base := (field? node "expression").getD .null
        while optStr base "nodeType" == some "TupleExpression" &&
            (field? base "isInlineArray").bind (·.getBool?.toOption) == some false do
          match (field? base "components").bind (·.getArr?.toOption) with
          | some #[inner] => if inner.isNull then break else base := inner
          | _ => break
        if isTypeBuiltinCall base then
          if !inWriteTarget && #[some "min", some "max"].contains (optStr node "memberName") &&
              isUnsignedTypeArg base &&
              (field? base "names").bind (·.getArr?.toOption) == some #[] &&
              (field? node "referencedDeclaration").all (·.isNull) then
            return
          failAt node ("Solidity 0.7.6 scalar slice admits only " ++
            "type(uintN).min and type(uintN).max")
      if !ty.isEmpty then
        if ty.contains '[' ||
            (ty.startsWith "struct " &&
              !isLegacyMemoryStructUse kind ty node allowStructTypeName env) ||
            ty.startsWith "enum " ||
            (ty.startsWith "int" && !ty.startsWith "int_const") ||
            (ty.startsWith "bytes " && ty != "bytes memory") ||
            ty == "string" || ty.startsWith "string " then
          failAt node s!"Solidity 0.7.6 scalar slice does not support type {ty}"
        if let some width := fixedBytesWidth? ty then
          unless width == 32 do
            failAt node s!"Solidity 0.7.6 scalar slice does not support type {ty}"
      if kind == "VariableDeclaration" && ty == "bytes" then
        let isState := (field? node "stateVariable").bind (·.getBool?.toOption) == some true
        let isConst := (field? node "constant").bind (·.getBool?.toOption) == some true
        unless optStr node "storageLocation" == some "memory" && !isState && !isConst do
          failAt node "Solidity 0.7.6 byte decoding requires a bytes memory parameter or local"
      if kind == "Identifier" && ty == "bytes memory" then
        if let some id := (field? node "referencedDeclaration").bind (·.getInt?.toOption) then
          if id < 0 || env.stateVars.contains id.toNat || env.numericConstants.contains id.toNat then
            failAt node "Solidity 0.7.6 byte decoding requires a bytes memory parameter or local"
      if kind == "VariableDeclarationStatement" then
        let decls := (field? node "declarations").bind (·.getArr?.toOption) |>.getD #[]
        if decls.any (fun d => !d.isNull && nodeTypeStr d == "bytes") then
          let init := field? node "initialValue" |>.getD Json.null
          unless decls.size == 1 && optStr init "nodeType" == some "Identifier" &&
              nodeTypeStr init == "bytes memory" do
            failAt node "Solidity 0.7.6 bytes locals require an existing memory buffer"
      if kind == "Mapping" then
        let keyTy := (field? node "keyType").map nodeTypeStr |>.getD ""
        let valTy := (field? node "valueType").map nodeTypeStr |>.getD ""
        if keyTy == "bytes" || keyTy.startsWith "bytes " then
          failAt node "Solidity 0.7.6 scalar slice does not support bytes mapping keys"
        if valTy == "bytes" || valTy.startsWith "bytes " then
          failAt node "Solidity 0.7.6 scalar slice does not support type bytes"
      if kind == "UnaryOperation" && optStr node "operator" == some "delete" &&
          (field? node "subExpression").map nodeTypeStr == some "bytes memory" then
        failAt node "Solidity 0.7.6 delete on bytes memory is outside the decoding slice"
      if kind == "UnaryOperation" && optStr node "operator" == some "delete" &&
          isLegacyStructDeleteTarget node then
        failAt node "Solidity 0.7.6 memory struct delete is outside this slice"
      if kind == "IndexAccess" then
        let baseTy := (field? node "baseExpression").map nodeTypeStr |>.getD ""
        if baseTy == "bytes memory" then
          failAt node "Solidity 0.7.6 bytes indexing may execute INVALID"
        if baseTy.startsWith "mapping(bytes " then
          failAt node "Solidity 0.7.6 scalar slice does not support bytes mapping keys"
      if kind == "MemberAccess" && (field? node "expression").map nodeTypeStr == some "bytes memory" &&
          optStr node "memberName" != some "length" && !ty.startsWith "function " then
        failAt node "Solidity 0.7.6 bytes memory supports only .length and internal helpers"
      if kind == "Assignment" then
        let lhs := field? node "leftHandSide" |>.getD Json.null
        let rhs := field? node "rightHandSide" |>.getD Json.null
        if nodeTypeStr lhs == "bytes memory" then
          unless optStr rhs "nodeType" == some "Identifier" && nodeTypeStr rhs == "bytes memory" do
            failAt node "Solidity 0.7.6 bytes assignment requires an existing memory buffer"
        if optStr lhs "nodeType" == some "TupleExpression" then
          let comps := (field? lhs "components").bind (·.getArr?.toOption) |>.getD #[]
          if comps.any (fun c => !c.isNull && nodeTypeStr c == "bytes memory") then
            failAt node "Solidity 0.7.6 bytes assignment requires an existing memory buffer"
          if comps.any (fun c =>
              !c.isNull &&
                let cTy := nodeTypeStr (unwrapLegacyParens 32 c)
                cTy.startsWith "struct " && cTy.endsWith " memory") then
            failAt node "Solidity 0.7.6 whole-struct memory assignment is outside this slice"
      if kind == "Conditional" then
        unless isLegacyScalarType ty do
          failAt node ("Solidity 0.7.6 scalar slice conditionals require an unsigned, bool, " ++
            "address, or bytes32 result")
        unless (← mType (← mField node "condition")) == "bool" do
          failAt node "Solidity 0.7.6 scalar slice conditional condition must be bool"
      if kind == "BinaryOperation" || kind == "Assignment" then
        if #[some "/", some "%", some "/=", some "%="].contains (optStr node "operator") then
          failAt node ("Solidity 0.7.6 division/modulo may execute INVALID; " ++
            "legacy exceptional halt is not modeled")
      if kind == "FunctionCall" && ty == "bytes memory" then
        failAt node "Solidity 0.7.6 byte construction is outside the decoding slice"
      if kind == "FunctionCall" && optStr node "kind" == some "typeConversion" then
        unless ty.startsWith "uint" || ty.startsWith "address" do
          failAt node "Solidity 0.7.6 scalar slice admits only unsigned/address conversions"
        for arg in (← mArr (← mField node "arguments")) do
          let source := nodeTypeStr arg
          -- `address(this)` is the only admitted contract-to-address conversion.
          let isThis := optStr arg "nodeType" == some "Identifier" &&
            optStr arg "name" == some "this" &&
            (field? arg "referencedDeclaration").bind (·.getInt?.toOption) == some (-28)
          unless source.startsWith "uint" || source.startsWith "address" ||
              source.startsWith "int_const" ||
              (ty.startsWith "address" && source.startsWith "contract " && isThis) do
            failAt node "Solidity 0.7.6 scalar slice admits only unsigned/address conversions"
      if kind == "MemberAccess" then
        let baseTy := (field? node "expression").map nodeTypeStr |>.getD ""
        if baseTy.startsWith "address" && (field? node "referencedDeclaration").all (·.isNull) then
          if optStr node "memberName" == some "balance" then
            failAt node "Solidity 0.7.6 scalar slice does not admit account balance reads"
          if #[some "call", some "delegatecall", some "staticcall", some "send",
              some "transfer"].contains (optStr node "memberName") then
            failAt node "Solidity 0.7.6 external calls are outside the scalar slice"
      if kind == "FunctionCall" && optStr node "kind" == some "functionCall" then
        let callee ← mField node "expression"
        let calleeTy := nodeTypeStr callee
        if (calleeTy.splitOn " external").length > 1 then
          failAt node "Solidity 0.7.6 external calls are outside the scalar slice"
        if ty.startsWith "tuple(" && (ty.splitOn "struct ").length > 1 &&
            !isLegacyInternalFnCallee callee env then
          failAt node s!"Solidity 0.7.6 scalar slice does not support type {ty}"
        if optStr callee "nodeType" == some "Identifier" then
          -- Legacy builtins retain duplicate negative overloadedDeclarations.
          -- Ordinary reference/overload resolution is checked by the lowering.
          if let some id := (field? callee "referencedDeclaration").bind (·.getInt?.toOption) then
            if id < 0 && id != -3 && !#[some "require", some "revert"].contains (optStr callee "name") then
              failAt node "Solidity 0.7.6 builtin call is outside the scalar slice"
        if optStr callee "nodeType" == some "MemberAccess" &&
            optStr callee "memberName" == some "decode" then
          if let some base := field? callee "expression" then
            if optStr base "nodeType" == some "Identifier" &&
                ((field? base "referencedDeclaration").bind (·.getInt?.toOption)).any (· < 0) then
              failAt node "Solidity 0.7.6 abi.decode is outside the scalar slice"
    let env ← get
    let memberIndexes? :=
      if inTupleWrite then none else legacyScalarStorageMemberIndexes? node env
    let kind := optStr node "nodeType"
    let mutatesUnary := kind == some "UnaryOperation" &&
      #[some "delete", some "++", some "--"].contains (optStr node "operator")
    let allowChildTypeName := kind == some "VariableDeclaration" &&
      optStr node "storageLocation" == some "memory" && (nodeTypeStr node).startsWith "struct "
    for (key, child) in fields do
      match memberIndexes?, key with
      | some indexes, "expression" =>
          indexes.forM (validateLegacySyntax · (readOnly := childReadOnly))
      | _, _ =>
        let childTupleWrite :=
          inWriteTarget && kind == some "TupleExpression" && key == "components"
        let childWrite :=
          (kind == some "Assignment" && key == "leftHandSide") ||
          (mutatesUnary && key == "subExpression") ||
          childTupleWrite
        validateLegacySyntax child (inWriteTarget := childWrite) (inTupleWrite := childTupleWrite)
          (readOnly := childReadOnly)
          (allowStructTypeName := allowChildTypeName && key == "typeName")
  | _ => pure ()

/-- Check a reached declaration and the constants, immutables and events it uses.
Solc links both identifiers and qualified members to their declaration IDs. -/
partial def validateLegacyDeclaration (root : Json) : M Unit := do
  let env ← get
  let constants := env.numericConstants
  let immutables := env.stateVars
  let events := env.eventDecls
  let mut seen : Std.HashSet Nat := {}
  let mut pending := [root]
  while let decl :: rest := pending do
    pending := rest
    unless optStr decl "nodeType" == some "VariableDeclaration" &&
        legacyPublicStructGetter decl env do
      validateLegacySyntax decl
    for id in referencedDecls decl ++ inlineAssemblyDeclRefs decl do
      let referenced := constants.find? id <|>
        (immutables.find? id).filter (optStr · "mutability" == some "immutable") <|>
        events.find? id
      if let some initializer := referenced then
        unless seen.contains id do
          seen := seen.insert id
          pending := initializer :: pending

/-- Validate each legacy declaration on first reach, inside its lowering recovery point. -/
def noteProfiledFn (fn : Json) : M Unit := do
  let env ← get
  if env.legacyWrapping then
    let id ← mNat (← mField fn "id")
    unless env.included.any (·.declId == id) do
      let stack := if env.stack.head? == some id then env.stack else id :: env.stack
      let file := env.nodeFile.find? id |>.getD env.currentFile
      (validateLegacyDeclaration fn).run' { env with stack, currentFile := file }
  noteFn fn

/-- The `literals` of every pragma directive of a source unit. -/
def pragmaLiterals (ast : Json) : Array (Array Json) :=
  match (field? ast "nodes").bind (·.getArr?.toOption) with
  | none => #[]
  | some nodes => nodes.filterMap fun node =>
    if optStr node "nodeType" == some "PragmaDirective" then
      (field? node "literals").bind (·.getArr?.toOption)
    else none

/-- The literals of `pragma abicoder <version>`. -/
def abicoderPragma (version : String) : Array Json := #[Json.str "abicoder", Json.str version]

/-- A source unit with `pragma abicoder v1`. -/
def abiCoderV1Pragma (ast : Json) : Bool :=
  (pragmaLiterals ast).contains (abicoderPragma "v1")

/-- Solidity 0.7.6 defaults to ABI coder v1. External decoding uses the
target contract's source unit, including for inherited functions. -/
def legacyAbiV2 (ast : Json) : Bool :=
  (pragmaLiterals ast).any fun literals =>
    literals == #[Json.str "experimental", Json.str "ABIEncoderV2"] || literals == abicoderPragma "v2"

end Compiler.CompilationModel.SolidityImport
