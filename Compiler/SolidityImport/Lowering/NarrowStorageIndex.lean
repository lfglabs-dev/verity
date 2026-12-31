import Compiler.SolidityImport.ExprHelpers

/-!
# Narrow indexes into storage arrays

An assembly block can leave a local of a type narrower than a word with bits above its type.
`solc` cleans such a word at each typed use, with one exception: through via-IR, the bounds check
of a storage array compares the index as it stands, so a dirty `uint8` raises `Panic(0x32)` where
the model, which cleans it, reads or writes an element. The legacy pipeline cleans it first.

A word loaded across the length word of a buffer is dirty whenever the length is, so a root that
makes such a load does not import through via-IR when it reaches a storage array index of a type
narrower than `uint256`. The rule does not follow values: whether the index comes from the load is
not asked. A conversion to `uint256` cleans the word, so `a[uint256(v)]` is accepted.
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

end Compiler.CompilationModel.SolidityImport.Lowering
