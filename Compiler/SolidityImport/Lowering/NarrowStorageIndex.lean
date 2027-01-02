import Compiler.SolidityImport.ExprHelpers

/-!
# Narrow indexes into storage arrays

An assembly block can leave a local of a type narrower than a word with bits above its type.
`solc` cleans such a word at each typed use, with one exception: through via-IR, the bounds check
of a storage array compares the index as it stands, so a dirty `uint8` raises `Panic(0x32)` where
the model, which cleans it, reads or writes an element. The legacy pipeline cleans it first.

Two rules refuse such an index through via-IR. A conversion to another type cleans the word, so
`a[uint256(v)]` passes both.

1. `narrowStorageIndexes`. A word loaded across the length word of a buffer is dirty whenever the
   length is, so a root that makes such a load does not import when it reaches a storage array index
   of a type narrower than `uint256`. This rule does not follow values: whether the index comes from
   the load is not asked.
2. `dirtyStorageIndexes`. In any other root the index is refused when its value may come, unchanged,
   from a local that an assembly block assigns: through copies, helper arguments, results, modifier
   arguments, conditionals, `v++`, `&`, `|`, `^`, and conversions to its own type. Everything else
   that gives a narrow value cleans or checks it (arithmetic, also `unchecked`, shifts, a
   conversion to another type, a read from storage, memory or calldata, an ABI-decoded parameter).
   The order of statements is not looked at: a local that is dirty once counts as dirty everywhere.
   An assembly value that is visibly within the type (`and(x, 0xff)`) is clean.
-/

open Lean

namespace Compiler.CompilationModel.SolidityImport.Lowering

/-- `j` indexes a storage array (or `bytes storage`) by an unsigned integer narrower than a word. -/
private def narrowStorageIndex (j : Json) : Bool :=
  let described := fun (key inner : String) =>
    (((field? j key).bind (field? · "typeDescriptions")).bind (optStr · inner)).getD ""
  let base := described "baseExpression" "typeIdentifier"
  let index := described "indexExpression" "typeString"
  optStr j "nodeType" == some "IndexAccess" &&
    ((base.startsWith "t_array$" && base.contains "_storage") ||
      base.startsWith "t_bytes_storage") &&
    index.startsWith "uint" && index != "uint256"

/-- The functions and modifiers a node may run: what it refers to, what virtual dispatch or
`super` makes of it, and every modifier of the same name. -/
private def bodiesOf (env : Env) (seen : List Nat) (j : Json) : List (Nat × Json) :=
  ["referencedDeclaration", "function"].flatMap fun key =>
    match (field? j key).bind (·.getNat?.toOption) with
    | none => []
    | some id =>
        let functions := (id :: (effectCallTarget? env seen j id).toList).filterMap fun target =>
          (env.funs.find? target).map (target, ·)
        let modifiers := match (env.modifiers.find? id).bind (optStr · "name") with
          | none => []
          | some name => env.modifiers.fold (init := []) fun found mid decl =>
              if optStr decl "name" == some name then (mid, decl) :: found else found
        functions ++ modifiers

/-- The narrow storage array indexes in `j` and in the functions and modifiers it reaches, each
with the function or modifier it stands in. `state` holds those already visited and the result. -/
private partial def collectNarrowStorageIndexes (env : Env) (stack : List Nat) (j : Json)
    (state : List Nat × Array (Json × List Nat)) : List Nat × Array (Json × List Nat) :=
  match j with
  | .arr xs => xs.foldl (fun state x => collectNarrowStorageIndexes env stack x state) state
  | .obj o => Id.run do
      let mut state := state
      if narrowStorageIndex j then state := (state.1, state.2.push (j, stack))
      for (id, decl) in bodiesOf env stack j do
        unless state.1.contains id do
          state := collectNarrowStorageIndexes env (id :: stack) decl (id :: state.1, state.2)
      return o.foldl (fun state _ child => collectNarrowStorageIndexes env stack child state) state
  | _ => state

/-- Every narrow storage array index the root `fn` reaches, with the call stack that leads to it. -/
def narrowStorageIndexes (env : Env) (fn : Json) : Array (Json × List Nat) :=
  let root := ((field? fn "id").bind (·.getNat?.toOption)).toList
  (collectNarrowStorageIndexes env root fn (root, #[])).2

/-- Where a value of unknown origin comes from: dirty as soon as any local is. -/
private def unknownOrigin : Nat := 0

private def typeStringOf (j : Json) : String :=
  ((field? j "typeDescriptions").bind (optStr · "typeString")).getD ""

private def typeIdentifierOf (j : Json) : String :=
  ((field? j "typeDescriptions").bind (optStr · "typeIdentifier")).getD ""

private def itemsOf (j : Json) (key : String) : List Json :=
  match field? j key with
  | some (.arr xs) => xs.toList
  | _ => []

private def natOf (j : Json) (key : String) : Option Nat :=
  (field? j key).bind (·.getNat?.toOption)

/-- The declarations of a parameter list: id and type. -/
private def parametersOf (decl : Json) (key : String) : List (Nat × String) :=
  (((field? decl key).map (itemsOf · "parameters")).getD []).filterMap fun p =>
    (natOf p "id").map (·, typeStringOf p)

private def withoutParens : Nat → Json → Json
  | 0, j => j
  | fuel + 1, j =>
      match optStr j "nodeType", itemsOf j "components" with
      | some "TupleExpression", [inner] => withoutParens fuel inner
      | _, _ => j

/-- The locals whose word, as it stands, may be the value of type `ty` of the expression `j` (of
one of its components, for several values). An expression of another type is converted, and so
cleaned, before it gets type `ty`. -/
private partial def originsOf (env : Env) (stack : List Nat) (ty : String) (j : Json) : List Nat :=
  let child := fun key => ((field? j key).map (originsOf env stack ty)).getD [unknownOrigin]
  let results := fun (decls : List (Nat × Json)) =>
    decls.flatMap fun (_, decl) => (parametersOf decl "returnParameters").filterMap
      fun (id, resultTy) => if resultTy == ty then some id else none
  let operator := optStr j "operator"
  let own := typeStringOf j
  match optStr j "nodeType" with
  | some "TupleExpression" => (itemsOf j "components").flatMap (originsOf env stack ty)
  | some nodeType =>
      if own != "" && own != ty && !own.startsWith "tuple(" then [] else
      match nodeType with
      | "Identifier" => [(natOf j "referencedDeclaration").getD unknownOrigin]
      | "Conditional" => child "trueExpression" ++ child "falseExpression"
      | "Assignment" =>
          if operator == some "=" then child "rightHandSide"
          else if ["&=", "|=", "^="].any (some · == operator) then
            child "leftHandSide" ++ child "rightHandSide"
          else []
      | "UnaryOperation" =>
          if (natOf j "function").isSome then results (bodiesOf env stack j)
          else if (field? j "prefix") == some (.bool true) && operator != some "~" then []
          else child "subExpression"
      | "BinaryOperation" =>
          if (natOf j "function").isSome then results (bodiesOf env stack j)
          else if ["&", "|", "^"].any (some · == operator) then
            child "leftExpression" ++ child "rightExpression"
          else []
      | "FunctionCall" =>
          if optStr j "kind" == some "typeConversion" then
            (itemsOf j "arguments").flatMap (originsOf env stack ty)
          else if optStr j "kind" == some "structConstructorCall" then []
          else
            let callee := withoutParens 64 ((field? j "expression").getD .null)
            let calleeTy := typeIdentifierOf callee
            if calleeTy.startsWith "t_function_internal" then
              match bodiesOf env stack callee with
              | [] => [unknownOrigin]
              | decls => results decls
            else if calleeTy.startsWith "t_function_unwrap" then
              (itemsOf j "arguments").flatMap fun arg =>
                originsOf env stack (typeStringOf arg) arg
            else if calleeTy.startsWith "t_function_" then []
            else [unknownOrigin]
      | "Literal" | "MemberAccess" | "IndexAccess" => []
      | _ => [unknownOrigin]
  | none => []

/-- An upper bound of a Yul value, `2^256 - 1` when nothing is known. -/
private partial def yulUpperBound (j : Json) : Nat :=
  let word := 2 ^ 256 - 1
  match optStr j "nodeType" with
  | some "YulLiteral" =>
      let text := (optStr j "value").getD ""
      ((Compiler.Hex.parseHexNat? text <|> text.toNat?).getD word)
  | some "YulFunctionCall" =>
      match (field? j "functionName").bind (optStr · "name"), itemsOf j "arguments" with
      | some "and", [a, b] => min (yulUpperBound a) (yulUpperBound b)
      | some "byte", [_, _] => 0xff
      | some "shr", [shift, a] =>
          if optStr shift "nodeType" == some "YulLiteral" then
            yulUpperBound a / 2 ^ min 256 (yulUpperBound shift)
          else word
      | some "iszero", [_] | some "eq", [_, _] | some "lt", [_, _] | some "gt", [_, _]
      | some "slt", [_, _] | some "sgt", [_, _] => 1
      | _, _ => word
  | _ => word

/-- What the code a root reaches does with narrow values: its locals and their types, where the
value of each may come from, the locals that assembly may leave dirty, whether a value goes where
it is not followed, and the storage array indexes with their origins. -/
private structure ValueFlow where
  visited : List Nat
  locals : List (Nat × String) := []
  edges : List (Nat × List Nat) := []
  assembly : List (Nat × Nat) := []
  escapes : List (List Nat) := []
  indexes : Array (Json × List Nat × List Nat) := #[]

/-- The assignments to Solidity locals in the Yul node `j`, `refs` being the locals its identifiers
name by source position. -/
private partial def collectYulAssignments (refs : List (String × Nat)) (j : Json)
    (flow : ValueFlow) : ValueFlow :=
  let named := fun (node : Json) => (optStr node "src").bind fun src => List.lookup src refs
  match j with
  | .arr xs => xs.foldl (fun flow x => collectYulAssignments refs x flow) flow
  | .obj o =>
      let flow := if optStr j "nodeType" == some "YulAssignment" then
          let targets := (itemsOf j "variableNames").filterMap named
          let value := (field? j "value").getD .null
          let bound := if targets.length == 1 then yulUpperBound value else 2 ^ 256 - 1
          { flow with assembly := targets.map (·, bound) ++ flow.assembly }
        else flow
      o.foldl (fun flow _ child => collectYulAssignments refs child flow) flow
  | _ => flow

/-- Add what `j`, and the functions and modifiers it reaches, do to `flow`. `results` are the
return parameters of the function `j` stands in. -/
private partial def collectValueFlow (env : Env) (stack : List Nat) (results : List (Nat × String))
    (j : Json) (flow : ValueFlow) : ValueFlow :=
  match j with
  | .arr xs => xs.foldl (fun flow x => collectValueFlow env stack results x flow) flow
  | .obj o => Id.run do
      let mut flow := flow
      let origins := originsOf env stack
      -- The arguments go to the parameters of every function of `decls`. A library function
      -- attached to the type of `receiver` takes it first.
      let pass := fun (flow : ValueFlow) (decls : List (Nat × Json)) (args receiver : List Json) =>
        let lost := (receiver ++ args).map fun arg => origins (typeStringOf arg) arg
        if decls.isEmpty then { flow with escapes := lost ++ flow.escapes } else
        decls.foldl (init := flow) fun flow (_, decl) =>
          let parameters := parametersOf decl "parameters"
          let args := if parameters.length == args.length + 1 then receiver ++ args else args
          if parameters.length != args.length then { flow with escapes := lost ++ flow.escapes }
          else
            let edges := (parameters.zip args).map fun (parameter, arg) =>
              (parameter.1, origins parameter.2 arg)
            { flow with edges := edges ++ flow.edges }
      let nodeType := (optStr j "nodeType").getD ""
      let mut results := results
      match nodeType with
      | "FunctionDefinition" => results := parametersOf j "returnParameters"
      | "VariableDeclaration" =>
          if let some id := natOf j "id" then
            unless field? j "stateVariable" == some (.bool true) do
              flow := { flow with locals := (id, typeStringOf j) :: flow.locals }
      | "VariableDeclarationStatement" =>
          if let some value := field? j "initialValue" then
            unless value.isNull do
              for decl in itemsOf j "declarations" do
                if let some id := natOf decl "id" then
                  flow := { flow with edges := (id, origins (typeStringOf decl) value) :: flow.edges }
      | "Assignment" =>
          if ["=", "&=", "|=", "^="].any (some · == optStr j "operator") then
            let left := withoutParens 64 ((field? j "leftHandSide").getD .null)
            let targets := if optStr left "nodeType" == some "TupleExpression" then
              (itemsOf left "components").map (withoutParens 64) else [left]
            let value := (field? j "rightHandSide").getD .null
            for target in targets do
              if optStr target "nodeType" == some "Identifier" then
                if let some id := natOf target "referencedDeclaration" then
                  flow := { flow with edges := (id, origins (typeStringOf target) value) :: flow.edges }
      | "Return" =>
          if let some value := field? j "expression" then
            unless value.isNull do
              let edges := results.map fun (id, ty) => (id, origins ty value)
              flow := { flow with edges := edges ++ flow.edges }
      | "ModifierInvocation" =>
          let args := itemsOf j "arguments"
          unless args.isEmpty do
            flow := pass flow (bodiesOf env stack ((field? j "modifierName").getD .null)) args []
      | "FunctionCall" =>
          let callee := withoutParens 64 ((field? j "expression").getD .null)
          if (typeIdentifierOf callee).startsWith "t_function_internal" then
            flow := pass flow (bodiesOf env stack callee) (itemsOf j "arguments")
              (field? callee "expression").toList
      | "BinaryOperation" | "UnaryOperation" =>
          if (natOf j "function").isSome then
            flow := pass flow (bodiesOf env stack j)
              (["leftExpression", "rightExpression", "subExpression"].filterMap (field? j)) []
      | "InlineAssembly" =>
          let refs := (itemsOf j "externalReferences").filterMap fun ref => do
            guard ((field? ref "suffix").isNone)
            return (← optStr ref "src", ← natOf ref "declaration")
          flow := collectYulAssignments refs ((field? j "AST").getD .null) flow
      | _ => pure ()
      if narrowStorageIndex j then
        let index := (field? j "indexExpression").getD .null
        flow := { flow with indexes := flow.indexes.push (j, stack, origins (typeStringOf index) index) }
      for (id, decl) in bodiesOf env stack j do
        unless flow.visited.contains id do
          flow := collectValueFlow env (id :: stack) [] decl { flow with visited := id :: flow.visited }
      return o.foldl (fun flow _ child => collectValueFlow env stack results child flow) flow
  | _ => flow

/-- Every storage array index the root `fn` reaches whose narrow value may have bits above its
type, with the call stack that leads to it. -/
def dirtyStorageIndexes (env : Env) (fn : Json) : Array (Json × List Nat) := Id.run do
  let root := (natOf fn "id").toList
  if (collectNarrowStorageIndexes env root fn (root, #[])).2.isEmpty then return #[]
  let flow := collectValueFlow env root [] fn { visited := root }
  let fits := fun (ty : String) (bound : Nat) =>
    ty.startsWith "uint" && ((ty.drop 4).toNat?).any (bound < 2 ^ ·)
  let mut dirty : List Nat := flow.assembly.filterMap fun (id, bound) =>
    match flow.locals.lookup id with
    | some ty =>
        if ty == "uint256" || ty.contains ' ' || fits ty bound then none else some id
    | none => some id
  if dirty.isEmpty then return #[]
  let isDirty := fun (dirty : List Nat) (origins : List Nat) =>
    origins.any fun id => id == unknownOrigin || dirty.contains id
  for _ in [0:flow.edges.length + 1] do
    let more := flow.edges.filterMap fun (id, origins) =>
      if !dirty.contains id && (flow.locals.lookup id).isSome && isDirty dirty origins then some id
      else none
    if more.isEmpty then break
    dirty := more.eraseDups ++ dirty
  -- A dirty value passed to a function pointer may come back anywhere.
  let escaped := flow.escapes.any (isDirty dirty)
  return (flow.indexes.filter fun (_, _, origins) => escaped || isDirty dirty origins).map
    fun (index, stack, _) => (index, stack)

end Compiler.CompilationModel.SolidityImport.Lowering
