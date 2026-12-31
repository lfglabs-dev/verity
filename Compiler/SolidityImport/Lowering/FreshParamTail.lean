import Compiler.SolidityImport.ExprHelpers
import Compiler.SolidityImport.YulBufferMcopy

/-!
# Memory after the last `bytes memory` parameter of a root

solc decodes the memory parameters of an external function in order and ends each `bytes` payload
with a zero word (`mstore(add(data, length), 0)`), so nothing but zeros follows the last one until
the function writes or allocates memory. `AbiLowering.bytesMemoryHead` leaves the same bytes. An
assembly `mload` that runs past the payload of that parameter therefore reads known bytes, for any
length (an empty payload included), as long as neither side has written there before the load.

The importer does not mirror solc's heap: a scalarized struct allocates nothing in the model, and
indexing `msg.data` copies it to memory in the model only. So two independent conditions must both
hold, one per side.

1. solc's side, on the source (`leavesHeapAlone`). Every node the root reaches is of a listed kind,
   and the only expressions of a reference type (`bytes`, `string`, arrays, structs, mappings) are
   names of the root's own parameters, names of the `bytes memory` parameters of the helpers they
   are passed to, and locals of the root declared once as the last memory parameter and never
   assigned. A value may be read directly from such a name (`p.length`, `c[i]`, `s.a`). Any other
   expression of a reference type is refused wherever it stands, a bare statement included: a
   `bytes` constant, for one, is copied to memory at each read. The exception is a value whose
   evaluation ends the execution and calls no function: no load can follow it.
2. The model's side, on the lowered root (`loadBeforeAnyWrite`). From the end of that parameter's
   decoding to the load, on every path that reaches it, there are only listed statements and
   expressions, none of which writes memory at or above `0x40` or moves the free memory pointer. A
   loop around the load counts whole.

The second condition does not depend on the first: a change of the importer that makes it allocate
for a source form it did not allocate for is refused here without anyone revisiting the list of
source forms, and a new `Stmt` or `Expr` constructor is refused until it is listed.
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

private def declarationOf (j : Json) : Option Nat :=
  (field? j "referencedDeclaration").bind (·.getNat?.toOption)

/-- `j` names one of the declarations `names`. -/
private def isNameOf (names : List Nat) (j : Json) : Bool :=
  optStr j "nodeType" == some "Identifier" && (declarationOf j).any names.contains

private def isMemoryBytesName (names : List Nat) (j : Json) : Bool :=
  isNameOf names j && typeOf j == "bytes memory"

/-- A declaration `bytes memory q = p;` of one variable, `p` being one of `names`. -/
private def aliasDeclaration? (names : List Nat) (j : Json) : Option Nat :=
  match nodes j "declarations" with
  | #[declared] =>
      if typeOf declared == "bytes" && optStr declared "storageLocation" == some "memory" &&
          isMemoryBytesName names ((field? j "initialValue").getD .null) then
        (field? declared "id").bind (·.getNat?.toOption)
      else none
  | _ => none

/-- `last` and the locals declared in `j` as another name of it. -/
private partial def aliasesOf (last : List Nat) (j : Json) : List Nat :=
  match j with
  | .arr xs => xs.foldl aliasesOf last
  | .obj o =>
      if optStr j "nodeType" == some "VariableDeclarationStatement" then
        (aliasDeclaration? last j).toList ++ last
      else o.foldl (fun names _ child => aliasesOf names child) last
  | _ => last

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
function. `seen` are the functions being checked, `names` the declarations of a reference type
that may be named, `last` those of them that name the last memory parameter. -/
private partial def leavesHeapAlone (env : Env) (inRoot : Bool) (names last seen : List Nat)
    (j : Json) : Bool :=
  let go := leavesHeapAlone env inRoot names last seen
  let sub := fun key => (field? j key).getD .null
  -- The evaluation ends the execution, whatever it writes.
  let terminal := fun (value : Json) => go value || !runsFunctionBody value
  let scalar := fun (value : Json) => !isReferenceType (typeOf value) && go value
  let argument := fun (value : Json) => isMemoryBytesName names value || scalar value
  -- Statements carry no type; every expression does.
  if (field? j "typeDescriptions").isSome && isReferenceType (typeOf j) then isNameOf names j else
  match j with
  | .arr xs => xs.all go
  | .obj o =>
      let children := fun (_ : Unit) => o.foldl (fun ok _ child => ok && go child) true
      match optStr j "nodeType" with
      | none => children ()
      | some "Identifier" => constantLeavesHeapAlone env inRoot seen j
      | some "MemberAccess" =>
          constantLeavesHeapAlone env inRoot seen j && go (sub "expression")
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
            (aliasDeclaration? last j).isSome
      | some "Return" =>
          let value := sub "expression"
          value.isNull || (if inRoot then terminal value else go value)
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
  /-- A constant (of a value type here) is evaluated where it is read. -/
  constantLeavesHeapAlone (env : Env) (inRoot : Bool) (seen : List Nat) (j : Json) : Bool :=
    match declarationOf j with
    | some id =>
        match env.numericConstants.find? id with
        | some decl =>
            let value := (field? decl "value").getD .null
            optStr value "nodeType" == some "Literal" ||
              (!seen.contains id && leavesHeapAlone env inRoot [] [] (id :: seen) value)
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
          | some body =>
              let names := ((list "parameters").filter (isReferenceType <| typeOf ·)).toList.filterMap
                fun p => (field? p "id").bind (·.getNat?.toOption)
              leavesHeapAlone env false names [] (id :: seen) body
          | none => false

/-- Follow a pointer (or length) through bindings written exactly once. -/
private def onceBoundSource (bindings : List (String × Expr)) : Nat → Expr → Expr
  | fuel + 1, .localVar name =>
      match bindings.filter (·.1 == name) with
      | [(_, value@(.localVar _))] | [(_, value@(.add (.localVar _) (.literal 32)))] =>
          onceBoundSource bindings fuel value
      | _ => .localVar name
  | _, e => e

/-- Expressions that write no memory above `0x3f`. Anything not listed is refused. -/
private def quietExpr : Expr → Bool
  | .literal _ | .localVar _ | .immutable _ | .storage _ | .storageAddr _ | .caller
  | .contractAddress | .txOrigin | .chainid | .msgValue | .selfBalance | .blockTimestamp
  | .blockNumber | .blobbasefee | .baseFee | .gasPrice | .calldatasize | .returndataSize => true
  | .mload a | .tload a | .calldataload a | .bitNot a | .logicalNot a => quietExpr a
  | .add a b | .sub a b | .mul a b | .div a b | .sdiv a b | .mod a b | .smod a b | .bitAnd a b
  | .bitOr a b | .bitXor a b | .shl a b | .shr a b | .sar a b | .byte a b | .signextend a b
  | .eq a b | .ge a b | .gt a b | .sgt a b | .lt a b | .slt a b | .le a b | .logicalAnd a b
  | .logicalOr a b => quietExpr a && quietExpr b
  | _ => false

/-- Whether every path through the statements ends the execution. -/
private partial def endsExecution (stmts : List Stmt) : Bool :=
  match stmts.getLast? with
  | some (.ite _ yes no) => endsExecution yes && endsExecution no
  | some (.revertError _ _) | some (.panicCode _) | some (.panic _) | some (.return _)
  | some (.returnValues _) | some (.returnArray _) | some (.returnBytes _)
  | some (.returnStorageWords _) | some (.returnCodeData _) | some .revertEmpty
  | some .revertReturndata | some .returnReturndata | some (.revertMemory _ _) | some .stop => true
  | some (.ecm mod _) =>
      mod == Compiler.ECM.SolidityReturnMemory.module ||
        mod == Compiler.ECM.SolidityReturnRawMemory.module ||
        mod == Compiler.ECM.SolidityRevertMemory.module
  | _ => false

/-- Whether the execution that continues after `s` has written no memory above `0x3f`: the only
memory write listed is an `mstore` at a literal offset that ends below `0x40`, and what a branch
that ends the execution writes does not matter. Anything not listed is refused. -/
private partial def quietStmt : Stmt → Bool
  | .letVar _ e | .assignVar _ e | .setStorage _ e | .setStorageAddr _ e
  | .setStorageWord _ _ e | .require e _ => quietExpr e
  | .requireError cond _ args => quietExpr cond && args.all quietExpr
  | .tstore a b => quietExpr a && quietExpr b
  | .mstore (.literal offset) value => offset + 32 ≤ 0x40 && quietExpr value
  | .ite cond yes no => quietExpr cond && [yes, no].all fun branch =>
      endsExecution branch || branch.all quietStmt
  | .forEach _ count body => quietExpr count && body.all quietStmt
  | .forEachWhile _ count guard body =>
      quietExpr count && quietExpr guard && body.all quietStmt
  | .unsafeBlock _ body => body.all quietStmt
  | s => endsExecution [s]

/-- `none` when `stmts` do not bind `mark`, which the load does just before it reads; otherwise
whether every path from the start of `stmts` to that binding is quiet. -/
private partial def quietUntil (mark : String) : List Stmt → Option Bool
  | [] => none
  | s :: rest =>
      let here := match s with
        | .letVar name _ => if name == mark then some true else none
        | .ite cond yes no =>
            (quietUntil mark yes <|> quietUntil mark no).map (quietExpr cond && ·)
        -- An iteration before this one may have run the whole body.
        | .forEach _ _ body | .forEachWhile _ _ _ body =>
            (quietUntil mark body).map (quietStmt s && ·)
        | .unsafeBlock _ body => quietUntil mark body
        | _ => if (stmtBindings s).any (·.1 == mark) then some false else none
      here <|> (quietUntil mark rest).map (quietStmt s && ·)

/-- The statements after the decoding of the `bytes memory` parameter at `pointer`, whose last
statement zeroes the word after the payload (`AbiLowering.bytesMemoryHead`). -/
private def afterDecoding (pointer length : String) : List Stmt → List Stmt
  | .mstore (.add (.add (.localVar p) (.literal 32)) (.localVar l)) (.literal 0) :: rest =>
      if p == pointer && l == length then rest else afterDecoding pointer length rest
  | _ :: rest => afterDecoding pointer length rest
  | [] => []

/-- The model's side: the lowered root writes no memory above `0x3f`, and so leaves the free memory
pointer alone, between the decoding of the parameter and the load that binds `mark`. -/
def loadBeforeAnyWrite (body : List Stmt) (pointer length mark : String) : Bool :=
  (quietUntil mark (afterDecoding pointer length body)).getD false

/-- Whether a load through `site`, at a constant offset, reads the root `fn`'s last memory
parameter, a `bytes memory` one, while the memory after its payload is still zero. `body` is the
lowered root with its ABI prelude. The offset is capped far below any memory the model lacks. Both
conditions of the file header must hold. -/
def readsFreshParamTail (env : Env) (fn : Json) (body : List Stmt) (site : ByteLoadSite) : Bool :=
  Id.run do
    let params := nodes ((field? fn "parameters").getD .null) "parameters"
    let some last := (params.filter (optStr · "storageLocation" == some "memory")).back?
      | return false
    let some id := (field? last "id").bind (·.getNat?.toOption) | return false
    let some cb := env.calldataBytes.find? id | return false
    let code := (field? fn "body").getD .null
    let last := aliasesOf [id] code
    let names := last ++ params.toList.filterMap fun p =>
      if isReferenceType (typeOf p) then (field? p "id").bind (·.getNat?.toOption) else none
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
      !code.isNull &&
      leavesHeapAlone env true names last [((field? fn "id").bind (·.getNat?.toOption)).getD 0]
        code &&
      loadBeforeAnyWrite body cb.memoryPointer cb.lengthBinding site.sizeVar

end Compiler.CompilationModel.SolidityImport.Lowering
