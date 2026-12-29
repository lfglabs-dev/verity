import Compiler.SolidityImport.ExprHelpers

/-! Conservative admission for the initial Solidity 0.7.6 scalar slice.
The existing lowering remains responsible for admitting individual constructs.
This additional boundary prevents newer failure, ABI, and conversion semantics
from being silently applied to a legacy declaration. -/

open Lean
namespace Compiler.CompilationModel.SolidityImport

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
`mcopy`, `blobhash`, `blobbasefee`, `clz`), unbounded `mstore8`, state-modifying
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

private partial def validateLegacySyntax (node : Json) (readOnly : Bool := false) : M Unit := do
  match node with
  | .arr children => children.forM (validateLegacySyntax · (readOnly := readOnly))
  | .obj fields =>
    let mut childReadOnly := readOnly
    if let some kind := optStr node "nodeType" then
      unless #["FunctionDefinition", "ParameterList", "VariableDeclaration", "Block",
          "ExpressionStatement", "VariableDeclarationStatement", "IfStatement", "Return",
          "BinaryOperation", "UnaryOperation", "Assignment", "Identifier", "Literal",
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
      if kind == "FunctionDefinition" then
        -- Nonpayable functions may write storage and emit; value transfer is not admitted.
        let mutability := optStr node "stateMutability"
        unless #[some "pure", some "view", some "nonpayable"].contains mutability do
          failAt node "Solidity 0.7.6 scalar slice does not admit payable functions"
        childReadOnly := #[some "pure", some "view"].contains mutability
      if let some ty := (field? node "typeDescriptions").bind (optStr · "typeString") then
        if ty.contains '[' || ty.startsWith "struct " || ty.startsWith "enum " ||
            (ty.startsWith "int" && !ty.startsWith "int_const") ||
            ty == "bytes" || ty == "string" ||
            ty.startsWith "bytes " || ty.startsWith "string " then
          failAt node s!"Solidity 0.7.6 scalar slice does not support type {ty}"
        if let some width := fixedBytesWidth? ty then
          unless width == 32 do
            failAt node s!"Solidity 0.7.6 scalar slice does not support type {ty}"
      if kind == "BinaryOperation" || kind == "Assignment" then
        if #[some "/", some "%", some "/=", some "%="].contains (optStr node "operator") then
          failAt node ("Solidity 0.7.6 division/modulo may execute INVALID; " ++
            "legacy exceptional halt is not modeled")
      if kind == "FunctionCall" && optStr node "kind" == some "typeConversion" then
        let target := (field? node "typeDescriptions").bind (optStr · "typeString") |>.getD ""
        unless target.startsWith "uint" || target.startsWith "address" do
          failAt node "Solidity 0.7.6 scalar slice admits only unsigned/address conversions"
        for arg in (← mArr (← mField node "arguments")) do
          let source := (field? arg "typeDescriptions").bind (optStr · "typeString") |>.getD ""
          -- `address(this)` is the only admitted contract-to-address conversion.
          let isThis := optStr arg "nodeType" == some "Identifier" &&
            optStr arg "name" == some "this" &&
            (field? arg "referencedDeclaration").bind (·.getInt?.toOption) == some (-28)
          unless source.startsWith "uint" || source.startsWith "address" ||
              source.startsWith "int_const" ||
              (target.startsWith "address" && source.startsWith "contract " && isThis) do
            failAt node "Solidity 0.7.6 scalar slice admits only unsigned/address conversions"
      if kind == "MemberAccess" && optStr node "memberName" == some "balance" then
        let baseTy := (field? node "expression").bind (field? · "typeDescriptions") |>.bind
          (optStr · "typeString") |>.getD ""
        if baseTy.startsWith "address" then
          failAt node "Solidity 0.7.6 scalar slice does not admit account balance reads"
      if kind == "FunctionCall" && optStr node "kind" == some "functionCall" then
        let callee ← mField node "expression"
        let ty := (field? callee "typeDescriptions").bind (optStr · "typeString") |>.getD ""
        if (ty.splitOn " external").length > 1 then
          failAt node "Solidity 0.7.6 external calls are outside the scalar slice"
        if optStr callee "nodeType" == some "Identifier" then
          -- Legacy builtins retain duplicate negative overloadedDeclarations.
          -- Ordinary reference/overload resolution is checked by the lowering.
          if let some id := (field? callee "referencedDeclaration").bind (·.getInt?.toOption) then
            if id < 0 && !#[some "require", some "revert"].contains (optStr callee "name") then
              failAt node ("Solidity 0.7.6 builtin call is outside the scalar slice " ++
                "(assert/INVALID is not modeled)")
    for (_, child) in fields do
      validateLegacySyntax child (readOnly := childReadOnly)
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
