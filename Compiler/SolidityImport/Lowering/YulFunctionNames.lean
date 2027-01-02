import Compiler.SolidityImport.ExprHelpers

/-!
# User-defined Yul functions named like a builtin

The Yul builtins depend on the EVM version: before Osaka a contract may define its own `clz`,
before Cancun its own `mcopy`, `tload` or `tstore`, before London its own `basefee`. solc then
calls the user's function. Lowering and the effect analyses recognise a builtin by the name in a
`YulFunctionCall`, and have no EVM version at hand.

So the two are told apart once, before anything reads the AST: a Yul function that has the name
of a builtin the importer knows is renamed, in its definition and in its calls, to a name that no
builtin has and that its assembly block does not use. From there on it is a user-defined function
like any other. The calls of one assembly block are unambiguous: where a program defines a
function of that name, the name is no builtin of the selected version, and Yul does not let a
nested function or a variable shadow it. Renaming a bound name does not change a Yul program.
-/

open Lean

namespace Compiler.CompilationModel.SolidityImport.Lowering

/-- The names of the builtins of inline assembly, over all EVM versions, that the importer reads
anywhere. No lowering or analysis knows the others (`coinbase`, `sha3`, `extcall`): a function of
such a name is already a user-defined one. A builtin that gets a lowering must be added here:
`scripts/check_importer_name_selection.py` compares this list with its `YUL_BUILTINS`. -/
private def yulBuiltinNames : List String :=
  ["add", "sub", "mul", "div", "sdiv", "mod", "smod", "exp", "not", "lt", "gt", "slt", "sgt",
   "eq", "iszero", "and", "or", "xor", "byte", "shl", "shr", "sar", "clz", "addmod", "mulmod",
   "signextend", "keccak256", "pop", "mload", "mstore", "mstore8", "sload", "sstore", "tload",
   "tstore", "mcopy", "gas", "address", "balance", "selfbalance", "caller", "callvalue",
   "calldataload", "calldatasize", "calldatacopy", "codecopy", "extcodesize", "extcodecopy",
   "returndatasize", "returndatacopy", "create", "create2", "call", "callcode",
   "delegatecall", "staticcall", "return", "revert", "invalid", "chainid", "basefee",
   "blobhash", "origin", "gasprice", "blockhash", "timestamp", "number", "verbatim"]

private def jsonFields (o : Json) : List (String × Json) :=
  match o with
  | .obj fields => fields.foldl (fun acc key value => (key, value) :: acc) []
  | _ => []

/-- Every `name` in `j`, and the names of the Yul functions it defines. -/
private partial def yulNamesIn (j : Json) (acc : List String × List String) :
    List String × List String :=
  match j with
  | .arr xs => xs.foldl (fun acc x => yulNamesIn x acc) acc
  | .obj _ =>
      let (all, functions) := (jsonFields j).foldl (fun acc (_, value) => yulNamesIn value acc) acc
      match optStr j "nodeType", optStr j "name" with
      | some "YulFunctionDefinition", some name => (name :: all, name :: functions)
      | _, some name => (name :: all, functions)
      | _, none => (all, functions)
  | _ => acc

/-- `base` followed by as many underscores as make it different from the names `used`. -/
private def unusedName (used : List String) : Nat → String → String
  | fuel + 1, base => if used.contains base then unusedName used fuel (base ++ "_") else base
  | 0, base => base

/-- Rename the Yul functions `names` in their definitions and calls. `sourceName` keeps the name the
source has, for messages. -/
private partial def renameYulFunctions (names : List (String × String)) (j : Json) : Json :=
  let renameName := fun (node : Json) =>
    match (optStr node "name").bind (List.lookup · names) with
    | some name => (node.setObjVal! "sourceName" ((field? node "name").getD .null)).setObjVal!
        "name" (.str name)
    | none => node
  match j with
  | .arr xs => .arr (xs.map (renameYulFunctions names))
  | .obj _ =>
      let j := Json.mkObj <| (jsonFields j).map fun (key, value) =>
        (key, if key == "functionName" then renameName value else renameYulFunctions names value)
      if optStr j "nodeType" == some "YulFunctionDefinition" then renameName j else j
  | _ => j

/-- Give every user-defined Yul function that has the name of a builtin a name of its own. -/
partial def separateYulFunctionNames (j : Json) : Json :=
  match j with
  | .arr xs => .arr (xs.map separateYulFunctionNames)
  | .obj _ =>
      if optStr j "nodeType" == some "InlineAssembly" then
        let (used, functions) := yulNamesIn j ([], [])
        let clashing := functions.eraseDups.filter yulBuiltinNames.contains
        if clashing.isEmpty then j
        else renameYulFunctions
          (clashing.map fun name => (name, unusedName used used.length s!"{name}_fn")) j
      else Json.mkObj <| (jsonFields j).map fun (key, value) =>
        (key, separateYulFunctionNames value)
  | _ => j

end Compiler.CompilationModel.SolidityImport.Lowering
