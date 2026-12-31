import Compiler.SolidityImport.ExprHelpers
import Compiler.SolidityImport.YulBufferMcopy

/-!
# Memory after the last `bytes memory` parameter of a root

solc decodes the memory parameters of an external function in order and ends each `bytes` payload
with a zero word (`mstore(add(data, length), 0)`), so nothing but zeros follows the last one until
the function writes or allocates memory. `AbiLowering.bytesMemoryHead` leaves the same bytes. An
assembly `mload` that runs past the payload of that parameter therefore reads known bytes, for any
length (an empty payload included), as long as no code before it touched the heap.

The importer does not mirror solc's heap (a scalarized struct allocates nothing in the model, an
encoding allocates elsewhere), so this is decided on the source: every node the root reaches must
be on a list of forms for which solc writes at most scratch memory (`0x00`-`0x3f`). Everything
else, and every node kind not listed, is taken to touch the heap.
-/

open Lean

namespace Compiler.CompilationModel.SolidityImport.Lowering

private def typeOf (j : Json) : String :=
  ((field? j "typeDescriptions").bind (optStr · "typeString")).getD ""

private def nodes (j : Json) (key : String) : Array Json :=
  ((field? j key).bind (·.getArr?.toOption)).getD #[]

/-- A type whose values solc may allocate, copy or encode in memory when it converts them. -/
private def isReferenceType (ty : String) : Bool :=
  ty == "" || ty == "bytes" || ty == "string" || ty.startsWith "struct " ||
    ty.startsWith "literal_string" || ty.startsWith "mapping(" || ty.contains '[' ||
    ty.contains " memory" || ty.contains " storage" || ty.contains " calldata"

private def isMemoryBytesName (j : Json) : Bool :=
  optStr j "nodeType" == some "Identifier" && typeOf j == "bytes memory"

private def isInternalFunction (callee : Json) : Bool :=
  ((field? callee "typeDescriptions").bind (optStr · "typeIdentifier")).any
    (·.startsWith "t_function_internal_")

/-- Whether evaluating `j` can run a function body, and so an assembly block, of this contract. -/
private partial def runsFunctionBody (j : Json) : Bool :=
  match j with
  | .arr xs => xs.any runsFunctionBody
  | .obj o =>
      isInternalFunction ((field? j "expression").getD .null) || (field? j "function").isSome ||
        o.foldl (fun found _ child => found || runsFunctionBody child) false
  | _ => false

/-- Yul builtins that write no memory. -/
private def readOnlyYulBuiltins : List String :=
  ["add", "sub", "mul", "div", "sdiv", "mod", "smod", "exp", "addmod", "mulmod", "signextend",
   "not", "lt", "gt", "slt", "sgt", "eq", "iszero", "and", "or", "xor", "byte", "shl", "shr",
   "sar", "mload", "calldataload", "calldatasize", "caller", "callvalue", "address", "timestamp",
   "number", "chainid", "sload"]

/-- Statements and declarations that touch the heap only through the nodes they contain. -/
private def transparentKinds : List String :=
  ["Block", "UncheckedBlock", "ExpressionStatement", "IfStatement", "ForStatement",
   "WhileStatement", "DoWhileStatement", "Break", "Continue", "Literal", "ElementaryTypeName",
   "UserDefinedTypeName", "IdentifierPath", "StructuredDocumentation", "InlineAssembly",
   "YulBlock", "YulAssignment", "YulVariableDeclaration", "YulTypedName", "YulIdentifier",
   "YulLiteral", "YulIf", "YulForLoop", "YulSwitch", "YulCase", "YulExpressionStatement",
   "YulBreak", "YulContinue"]

/-- Whether solc leaves the heap alone while it runs `j`. `inRoot`: a `return` here ends the
execution, so encoding its value cannot precede an assembly block unless the value itself calls a
function. `seen` are the functions being checked. -/
private partial def leavesHeapAlone (env : Env) (inRoot : Bool) (seen : List Nat) (j : Json) :
    Bool :=
  let go := leavesHeapAlone env inRoot seen
  let sub := fun key => (field? j key).getD .null
  -- The evaluation ends the execution, whatever it writes.
  let terminal := fun (value : Json) => go value || !runsFunctionBody value
  let scalar := fun (value : Json) => !isReferenceType (typeOf value) && go value
  let argument := fun (value : Json) => isMemoryBytesName value || scalar value
  match j with
  | .arr xs => xs.all go
  | .obj o =>
      let children := fun (_ : Unit) => o.foldl (fun ok _ child => ok && go child) true
      match optStr j "nodeType" with
      | none => children ()
      | some "Identifier" => constantLeavesHeapAlone env inRoot seen j
      | some "MemberAccess" =>
          !(typeOf j).contains " memory" && constantLeavesHeapAlone env inRoot seen j &&
            go (sub "expression")
      | some "BinaryOperation" =>
          (field? j "function").isNone && scalar (sub "leftExpression") &&
            scalar (sub "rightExpression")
      | some "UnaryOperation" => (field? j "function").isNone && scalar (sub "subExpression")
      | some "TupleExpression" =>
          (field? j "isInlineArray").bind (·.getBool?.toOption) == some false &&
            (nodes j "components").all fun c => c.isNull || scalar c
      | some "Conditional" =>
          scalar (sub "condition") && scalar (sub "trueExpression") &&
            scalar (sub "falseExpression")
      | some "Assignment" => !isReferenceType (typeOf j) && scalar (sub "leftHandSide") &&
          (scalar (sub "rightHandSide") || (typeOf (sub "rightHandSide")).startsWith "tuple(" &&
            go (sub "rightHandSide"))
      | some "IndexAccess" => go (sub "baseExpression") && scalar (sub "indexExpression")
      | some "VariableDeclarationStatement" =>
          let value := sub "initialValue"
          let declared := (nodes j "declarations").filter (!·.isNull)
          (declared.all (fun d => !isReferenceType (typeOf d)) && go value) ||
            (declared.size == 1 && declared.all (typeOf · == "bytes") && isMemoryBytesName value)
      | some "Return" =>
          let value := sub "expression"
          value.isNull || (if inRoot then terminal value else scalar value || go value &&
            (typeOf value).startsWith "tuple(")
      | some "RevertStatement" => terminal (Json.arr (nodes (sub "errorCall") "arguments"))
      | some "YulFunctionCall" =>
          (optStr (sub "functionName") "name").any readOnlyYulBuiltins.contains &&
            go (sub "arguments")
      | some "FunctionCall" =>
          let callee := sub "expression"
          let args := nodes j "arguments"
          if optStr j "kind" == some "typeConversion" then
            !isReferenceType (typeOf j) && args.all scalar
          else if optStr j "kind" != some "functionCall" then false
          else if isInternalFunction callee then
            let receiver := if optStr callee "nodeType" == some "MemberAccess" then
              field? callee "expression" else none
            receiver.all (fun r => (typeOf r).startsWith "type(" || argument r) &&
              args.all argument &&
              match (field? callee "referencedDeclaration").bind (·.getNat?.toOption) with
              | some id =>
                  match effectCallTarget? env seen callee id with
                  | some target => seen.contains target || bodyLeavesHeapAlone env seen target
                  | none => false
              | none => false
          else
            match optStr callee "nodeType",
                (field? callee "referencedDeclaration").bind (·.getInt?.toOption) with
            | some "Identifier", some (-3) => args.all scalar
            | some "Identifier", some (-19) => terminal (Json.arr args)
            | some "Identifier", some (-18) =>
                args[0]?.any scalar && (args.extract 1 args.size).all fun message =>
                  optStr message "nodeType" == some "Literal"
            | _, _ => false
      | some kind => transparentKinds.contains kind && children ()
  | _ => true
where
  /-- A constant is evaluated where it is read. -/
  constantLeavesHeapAlone (env : Env) (inRoot : Bool) (seen : List Nat) (j : Json) : Bool :=
    match (field? j "referencedDeclaration").bind (·.getNat?.toOption) with
    | some id =>
        match env.numericConstants.find? id with
        | some decl =>
            let value := (field? decl "value").getD .null
            optStr value "nodeType" == some "Literal" ||
              (!isReferenceType (typeOf value) && !seen.contains id &&
                leavesHeapAlone env inRoot (id :: seen) value)
        | none => true
    | none => true
  /-- An internal function without modifiers whose memory parameters are `bytes`. -/
  bodyLeavesHeapAlone (env : Env) (seen : List Nat) (id : Nat) : Bool :=
    match env.funs.find? id with
    | none => false
    | some fn =>
        let list := fun key => nodes ((field? fn key).getD .null) "parameters"
        (nodes fn "modifiers").isEmpty &&
          (list "parameters").all (fun p => !isReferenceType (typeOf p) ||
            (typeOf p == "bytes" && optStr p "storageLocation" == some "memory")) &&
          (list "returnParameters").all (fun p => !isReferenceType (typeOf p)) &&
          match (field? fn "body").filter (!·.isNull) with
          | some body => leavesHeapAlone env false (id :: seen) body
          | none => false

/-- Follow a pointer (or length) through bindings written exactly once. -/
private def onceBoundSource (bindings : List (String × Expr)) : Nat → Expr → Expr
  | fuel + 1, .localVar name =>
      match bindings.filter (·.1 == name) with
      | [(_, value@(.localVar _))] | [(_, value@(.add (.localVar _) (.literal 32)))] =>
          onceBoundSource bindings fuel value
      | _ => .localVar name
  | _, e => e

/-- Whether a load through `site`, at a constant offset, reads the root `fn`'s last memory
parameter, a `bytes memory` one, while the memory after its payload is still zero. `body` is the
lowered root with its ABI prelude. The offset is capped far below any memory the model lacks. -/
def readsFreshParamTail (env : Env) (fn : Json) (body : List Stmt) (site : ByteLoadSite) : Bool :=
  Id.run do
    let params := nodes ((field? fn "parameters").getD .null) "parameters"
    let some last := (params.filter (optStr · "storageLocation" == some "memory")).back?
      | return false
    let some id := (field? last "id").bind (·.getNat?.toOption) | return false
    let some cb := env.calldataBytes.find? id | return false
    let bindings := body.flatMap stmtBindings
    let once := fun name => (bindings.filter (·.1 == name)).length == 1
    let fuel := bindings.length + 1
    let atParam := match onceBoundSource bindings fuel (.localVar site.ptrVar) with
      | .add (.localVar pointer) (.literal 32) => pointer == cb.memoryPointer
      | _ => false
    let itsLength := match onceBoundSource bindings fuel (.localVar site.sizeVar) with
      | .localVar length => length == cb.lengthBinding
      | _ => false
    return optStr fn "kind" == some "function" && cb.inMemory && site.offVars.isEmpty && site.litOff ≤ 0x1000 && atParam && itsLength &&
      once cb.memoryPointer && once cb.lengthBinding && (nodes fn "modifiers").isEmpty &&
      (nodes ((field? fn "returnParameters").getD .null) "parameters").all (fun p =>
        !isReferenceType (typeOf p) || ["bytes", "string"].contains (typeOf p)) &&
      (field? fn "body").any (leavesHeapAlone env true [((field? fn "id").bind
        (·.getNat?.toOption)).getD 0])

end Compiler.CompilationModel.SolidityImport.Lowering
