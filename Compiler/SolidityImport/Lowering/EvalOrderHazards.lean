import Lean
import Compiler.SolidityImport.ExprHelpers

/-!
# Evaluation-order hazards between sibling expressions

Moved unchanged from `Import.lean` (#2837): the analyses the importer uses to
decide whether the evaluation order of sibling expressions is observable, through
stateful calls (`statefulCallIn`) or through memory that one sibling may write and
the other reads (`memoryWriteOrderHazard`). solc's order differs between
pipelines, so the importer fails closed on such siblings.
-/

open Lean

namespace Compiler.CompilationModel.SolidityImport.Lowering

/-- Stateful calls in sibling expressions need an independently validated order.
    A non-view declaration is conservatively treated as stateful even when its
    current body happens not to write. Unknown calls retain their usual rejection. -/
partial def statefulCallIn (j : Json) (env : Env) : Bool :=
  match j with
  | .arr xs => xs.any (fun child => statefulCallIn child env)
  | .obj o =>
      let isStateful (fid : Nat) : Bool :=
        match env.funs.find? fid with
        | some fn => ![some "pure", some "view"].contains (optStr fn "stateMutability")
        | none => false
      let own := if optStr j "nodeType" == some "FunctionCall" &&
          optStr j "kind" == some "functionCall" then
        let callee := (field? j "expression").getD Json.null
        match (field? callee "referencedDeclaration").bind (·.getNat?.toOption) with
        | some id =>
          let ptrStateful : Bool :=
            match env.fnPtrs.find? id with
            | some (.direct fid) => isStateful fid
            | some (.branch _ tFid fFid) => isStateful tFid || isStateful fFid
            | none => false
          ptrStateful || ((effectCallTarget? env [] callee id).map isStateful).getD true
        | none => false
      else if optStr j "nodeType" == some "BinaryOperation" ||
          optStr j "nodeType" == some "UnaryOperation" then
        match (field? j "function").bind (fun id => id.getNat?.toOption) with
        | some id =>
          let targetId := resolveInContracts env env.linearizedBases.toList id |>.getD id
          isStateful targetId
        | none => false
      else false
      o.foldl (fun found _ child => found || statefulCallIn child env) own
  | _ => false

/-- `T[N] memory`, `T[] memory`, `bytes`/`string memory` and memory structs are
    passed to internal functions by reference (`typeIdentifier` `…_memory_ptr`). -/
def memoryReferenceNode (j : Json) : Bool :=
  ((field? j "typeDescriptions").bind (optStr · "typeIdentifier")).any (·.endsWith "_memory_ptr")

/-- Some subexpression of `j` is a by-reference memory value, so evaluating `j`
    can read memory that an internal callee receiving that reference may write. -/
partial def memoryReferenceIn (j : Json) : Bool :=
  match j with
  | .arr xs => xs.any memoryReferenceIn
  | .obj o => memoryReferenceNode j || o.foldl (fun found _ child => found || memoryReferenceIn child) false
  | _ => false

/-- Yul `j` may write memory: a memory-writing builtin (`mstore`, the `*copy`
    family, calls returning into memory). A missing Yul AST counts as writing. -/
partial def yulMemoryWriteIn (j : Json) : Bool :=
  match j with
  | .null => true
  | .arr xs => xs.any yulMemoryWriteIn
  | .obj o =>
      let own := optStr j "nodeType" == some "YulFunctionCall" &&
        (((field? j "functionName").bind (optStr · "name")).any fun name =>
          ["mstore", "mstore8", "mcopy", "calldatacopy", "codecopy", "extcodecopy",
            "returndatacopy", "call", "callcode", "delegatecall", "staticcall"].contains name)
      own || o.foldl (fun found _ child => found || (child matches .obj _ | .arr _) && yulMemoryWriteIn child) false
  | _ => false

private def yulLitNat? (e : Json) : Option Nat :=
  if optStr e "nodeType" == some "YulLiteral" then
    (optStr e "value").bind fun raw => Compiler.Hex.parseHexNat? raw <|> raw.toNat?
  else none

private def isYulScratchRange (offNode lenNode : Json) : Bool :=
  match yulLitNat? offNode, yulLitNat? lenNode with
  | some off, some len => len == 0 || off + len ≤ 0x40
  | _, _ => false

/-- Whether Yul address `e` is `buf` or `add(buf, constLit)` for an unshadowed, unreassigned
`new bytes(...)` / `new string(...)` / `new T[](...)` local buffer `buf` private to the enclosing
callee body. -/
private def isPrivateLocalBufAddr (privateBufs : Array String) : Nat → Json → Bool
  | 0, _ => false
  | _ + 1, j =>
      if privateBufs.isEmpty then false
      else if optStr j "nodeType" == some "YulIdentifier" then
        (optStr j "name").any privateBufs.contains
      else if optStr j "nodeType" == some "YulFunctionCall" &&
          (field? j "functionName").bind (optStr · "name") == some "add" then
        match field? j "arguments" with
        | some (.arr #[a, b]) =>
            (optStr a "nodeType" == some "YulIdentifier" &&
              (optStr a "name").any privateBufs.contains &&
              (yulLitNat? b).any (· < 2 ^ 32)) ||
            (optStr b "nodeType" == some "YulIdentifier" &&
              (optStr b "name").any privateBufs.contains &&
              (yulLitNat? a).any (· < 2 ^ 32))
        | _ => false
      else false

private def yulDeclaredVarNames : Nat → Json → Array String
  | 0, _ => #[]
  | fuel + 1, .arr xs =>
      xs.foldl (fun acc x => acc ++ yulDeclaredVarNames fuel x) #[]
  | fuel + 1, j@(.obj o) =>
      let here : Array String :=
        if optStr j "nodeType" == some "YulVariableDeclaration" then
          match field? j "variables" with
          | some (.arr vs) => vs.filterMap (optStr · "name")
          | _ => #[]
        else #[]
      o.foldl (fun acc _ child =>
        if child matches .obj _ | .arr _ then acc ++ yulDeclaredVarNames fuel child
        else acc) here
  | _ + 1, _ => #[]

private def collectYulAssignments : Nat → Json → Array (Array String × Json)
  | 0, _ => #[]
  | fuel + 1, .arr xs =>
      xs.foldl (fun acc x => acc ++ collectYulAssignments fuel x) #[]
  | fuel + 1, j@(.obj o) =>
      let here : Array (Array String × Json) :=
        if optStr j "nodeType" == some "YulAssignment" then
          let vs := match field? j "variableNames" with
            | some (.arr arr) => arr.filterMap (optStr · "name")
            | _ => #[]
          #[(vs, (field? j "value").getD Json.null)]
        else #[]
      o.foldl (fun acc _ child =>
        if child matches .obj _ | .arr _ then acc ++ collectYulAssignments fuel child
        else acc) here
  | _ + 1, _ => #[]

private def collectUninitScalarLocalDecls : Nat → Json → Array (Nat × String)
  | 0, _ => #[]
  | fuel + 1, .arr xs =>
      xs.foldl (fun acc x => acc ++ collectUninitScalarLocalDecls fuel x) #[]
  | fuel + 1, j@(.obj o) =>
      let here : Array (Nat × String) :=
        if optStr j "nodeType" == some "VariableDeclarationStatement" then
          let noInit := match field? j "initialValue" with
            | none => true
            | some init => init.isNull
          if !noInit then #[]
          else match field? j "declarations" with
            | some (.arr #[decl]) =>
                match (field? decl "id").bind (·.getNat?.toOption), optStr decl "name" with
                | some did, some nm =>
                    if nm != "" && !memoryReferenceNode decl then #[(did, nm)] else #[]
                | _, _ => #[]
            | _ => #[]
        else #[]
      o.foldl (fun acc _ child =>
        if child matches .obj _ | .arr _ then acc ++ collectUninitScalarLocalDecls fuel child
        else acc) here
  | _ + 1, _ => #[]

/-- A leaf of a cursor sum other than the buffer: a small literal, or a Yul name that is not one
of `pointers` (the buffers, every variable holding a memory reference, and other cursors). The
name may still hold a distance to another buffer (`let d := sub(p, buf)`): this rule only orders
the write, and it is sound because the lowering of the write itself proves its place inside the
buffer's payload or rejects it. -/
private def isYulBufOffsetLeaf (pointers : Array String) (j : Json) : Bool :=
  (yulLitNat? j).any (· < 2 ^ 32) ||
    (optStr j "nodeType" == some "YulIdentifier" && (optStr j "name").any (!pointers.contains ·))

/-- The leaves of a sum of Yul `add` calls, in any nesting. -/
private def yulAddLeaves : Nat → Json → Array Json
  | 0, j => #[j]
  | fuel + 1, j =>
      if optStr j "nodeType" == some "YulFunctionCall" &&
          (field? j "functionName").bind (optStr · "name") == some "add" then
        match field? j "arguments" with
        | some (.arr #[a, b]) => yulAddLeaves fuel a ++ yulAddLeaves fuel b
        | _ => #[j]
      else #[j]

/-- `rhs` is a cursor into one of the buffers `baseBufs`: a sum of at least two leaves, in any
nesting (`add(buf, add(32, n))`, `add(add(buf, 32), n)`), exactly one of which is a buffer and
the others offsets (`isYulBufOffsetLeaf`). Two pointers, or a pointer that is not one of
`baseBufs`, do not make a cursor. -/
private def isYulBufCursorInit (baseBufs pointers : Array String) (rhs : Json) : Bool :=
  let leaves := yulAddLeaves 16 rhs
  let isBuffer := fun leaf => optStr leaf "nodeType" == some "YulIdentifier" &&
    (optStr leaf "name").any baseBufs.contains
  leaves.size ≥ 2 && (leaves.filter isBuffer).size == 1 &&
    leaves.all fun leaf => isBuffer leaf || isYulBufOffsetLeaf (baseBufs ++ pointers) leaf

private def collectAllVarDeclNames : Nat → Json → Array String
  | 0, _ => #[]
  | fuel + 1, .arr xs =>
      xs.foldl (fun acc x => acc ++ collectAllVarDeclNames fuel x) #[]
  | fuel + 1, j@(.obj o) =>
      let here : Array String :=
        if optStr j "nodeType" == some "VariableDeclaration" then
          match optStr j "name" with
          | some nm => if nm != "" then #[nm] else #[]
          | none => #[]
        else #[]
      o.foldl (fun acc _ child =>
        if child matches .obj _ | .arr _ then acc ++ collectAllVarDeclNames fuel child
        else acc) here
  | _ + 1, _ => #[]

private def collectNewMemLocalDecls : Nat → Json → Array (Nat × String)
  | 0, _ => #[]
  | fuel + 1, .arr xs =>
      xs.foldl (fun acc x => acc ++ collectNewMemLocalDecls fuel x) #[]
  | fuel + 1, j@(.obj o) =>
      let here : Array (Nat × String) :=
        if optStr j "nodeType" == some "VariableDeclarationStatement" then
          let isNewCall := match field? j "initialValue" with
            | some init =>
                optStr init "nodeType" == some "FunctionCall" &&
                  ((field? init "expression").bind (optStr · "nodeType")) == some "NewExpression"
            | none => false
          if !isNewCall then #[]
          else match field? j "declarations" with
            | some (.arr #[decl]) =>
                match (field? decl "id").bind (·.getNat?.toOption), optStr decl "name" with
                | some did, some nm =>
                    if nm != "" && memoryReferenceNode decl then #[(did, nm)] else #[]
                | _, _ => #[]
            | _ => #[]
        else #[]
      o.foldl (fun acc _ child =>
        if child matches .obj _ | .arr _ then acc ++ collectNewMemLocalDecls fuel child
        else acc) here
  | _ + 1, _ => #[]

private def refIdsIn : Nat → Json → Array Nat
  | 0, _ => #[]
  | f + 1, .arr ys => ys.foldl (fun acc y => acc ++ refIdsIn f y) #[]
  | f + 1, n@(.obj m) =>
      let own := match (field? n "referencedDeclaration").bind (·.getNat?.toOption) with
        | some rid => #[rid]
        | none => #[]
      m.foldl (fun acc _ c =>
        if c matches .obj _ | .arr _ then acc ++ refIdsIn f c else acc) own
  | _ + 1, _ => #[]

private def collectAssignedRefIds : Nat → Json → Array Nat
  | 0, _ => #[]
  | fuel + 1, .arr xs =>
      xs.foldl (fun acc x => acc ++ collectAssignedRefIds fuel x) #[]
  | fuel + 1, j@(.obj o) =>
      let here : Array Nat :=
        if optStr j "nodeType" == some "Assignment" then
          match field? j "leftHandSide" with
          | some lhs => refIdsIn 32 lhs
          | none => #[]
        else #[]
      o.foldl (fun acc _ child =>
        if child matches .obj _ | .arr _ then acc ++ collectAssignedRefIds fuel child
        else acc) here
  | _ + 1, _ => #[]

/-- The ids of the variables `delete x` resets in `j`. -/
private def collectDeletedIds : Nat → Json → Array Nat
  | 0, _ => #[]
  | fuel + 1, .arr xs =>
      xs.foldl (fun acc x => acc ++ collectDeletedIds fuel x) #[]
  | fuel + 1, j@(.obj o) =>
      let here := if optStr j "nodeType" == some "UnaryOperation" &&
          optStr j "operator" == some "delete" then
          refIdsIn 32 ((field? j "subExpression").getD Json.null)
        else #[]
      o.foldl (fun acc _ child =>
        if child matches .obj _ | .arr _ then acc ++ collectDeletedIds fuel child
        else acc) here
  | _ + 1, _ => #[]

/-- The names of every variable of `fn` holding a memory reference. -/
private def memoryPointerNames : Nat → Json → Array String
  | 0, _ => #[]
  | fuel + 1, .arr xs =>
      xs.foldl (fun acc x => acc ++ memoryPointerNames fuel x) #[]
  | fuel + 1, j@(.obj o) =>
      let here := if optStr j "nodeType" == some "VariableDeclaration" && memoryReferenceNode j then
          (optStr j "name").toArray
        else #[]
      o.foldl (fun acc _ child =>
        if child matches .obj _ | .arr _ then acc ++ memoryPointerNames fuel child
        else acc) here
  | _ + 1, _ => #[]

private def freshLocalBufferNames (fn : Json) : Array String :=
  let fnBody := (field? fn "body").getD Json.null
  let cands := collectNewMemLocalDecls 128 fnBody
  if cands.isEmpty then #[]
  else
    let reassigned := collectAssignedRefIds 128 fnBody
    let deleted := collectDeletedIds 128 fnBody
    let allDeclNames := collectAllVarDeclNames 128 fn
    let yulAssigns := collectYulAssignments 128 fnBody
    let baseBufs := cands.filterMap fun (did, nm) =>
      if reassigned.contains did || deleted.contains did ||
          (allDeclNames.filter (· == nm)).size != 1 ||
          yulAssigns.any (fun (vs, _) => vs.contains nm) then
        none
      else some nm
    if baseBufs.isEmpty then #[]
    else
      let pointers := memoryPointerNames 128 fn
      let cursorCands := collectUninitScalarLocalDecls 128 fnBody
      let cursorsBeside (others : Array String) := cursorCands.filterMap fun (did, nm) =>
        if reassigned.contains did || deleted.contains did ||
            (allDeclNames.filter (· == nm)).size != 1 then none
        else
          let myYul := yulAssigns.filter fun (vs, _) => vs.contains nm
          if !myYul.isEmpty && myYul.all (fun (vs, rhs) => vs == #[nm] &&
              isYulBufCursorInit baseBufs (pointers ++ others) rhs) then
            some nm
          else none
      -- A sum with another cursor adds two pointers.
      baseBufs ++ cursorsBeside (cursorsBeside #[])

/-- Yul `j` may write memory outside the ephemeral `[0x00, 0x40)` scratch words (or clobber `0x60`
without zeroing it) and outside fresh `privateBufs` local `new` allocations, so its order relative
to a sibling expression reading persistent memory is observable across `solc` pipelines. -/
private def yulPersistentWriteIn (privateBufs : Array String) : Nat → Json → Bool
  | 0, _ => true
  | _ + 1, .null => true
  | fuel + 1, .arr xs => xs.any (yulPersistentWriteIn privateBufs fuel)
  | fuel + 1, j@(.obj o) =>
      let own := optStr j "nodeType" == some "YulFunctionCall" &&
        match (field? j "functionName").bind (optStr · "name"), field? j "arguments" with
        | some "mstore", some (.arr #[a, v]) =>
            if isPrivateLocalBufAddr privateBufs 8 a then false
            else match yulLitNat? a with
              | some 0 | some 32 => false
              | some 96 => yulLitNat? v != some 0
              | _ => true
        | some "mstore8", some (.arr #[a, _]) =>
            if isPrivateLocalBufAddr privateBufs 8 a then false
            else match yulLitNat? a with
              | some off => off ≥ 0x40
              | none => true
        | some "mcopy", some (.arr #[dst, _, len])
        | some "calldatacopy", some (.arr #[dst, _, len])
        | some "codecopy", some (.arr #[dst, _, len])
        | some "returndatacopy", some (.arr #[dst, _, len]) =>
            !isYulScratchRange dst len && !isPrivateLocalBufAddr privateBufs 8 dst
        | some "extcodecopy", some (.arr #[_, dst, _, len]) =>
            !isYulScratchRange dst len && !isPrivateLocalBufAddr privateBufs 8 dst
        | some "call", some (.arr #[_, _, _, _, _, retOff, retLen])
        | some "callcode", some (.arr #[_, _, _, _, _, retOff, retLen]) =>
            !isYulScratchRange retOff retLen
        | some "delegatecall", some (.arr #[_, _, _, _, retOff, retLen])
        | some "staticcall", some (.arr #[_, _, _, _, retOff, retLen]) =>
            !isYulScratchRange retOff retLen
        | some name, _ =>
            ["mstore", "mstore8", "mcopy", "calldatacopy", "codecopy", "extcodecopy",
              "returndatacopy", "call", "callcode", "delegatecall", "staticcall"].contains name
        | _, _ => false
      own || o.foldl (fun found _ child =>
        found || (child matches .obj _ | .arr _) && yulPersistentWriteIn privateBufs fuel child) false
  | _ + 1, _ => false

/-- Yul `j` may read persistent memory (`0x40` free-memory pointer or arena memory `≥ 0x80`)
outside fresh `privateBufs` local `new` allocations. -/
private def yulPersistentReadIn (privateBufs : Array String) : Nat → Json → Bool
  | 0, _ => true
  | _ + 1, .null => true
  | fuel + 1, .arr xs => xs.any (yulPersistentReadIn privateBufs fuel)
  | fuel + 1, j@(.obj o) =>
      let own := optStr j "nodeType" == some "YulFunctionCall" &&
        match (field? j "functionName").bind (optStr · "name"), field? j "arguments" with
        | some "mload", some (.arr #[a]) =>
            if isPrivateLocalBufAddr privateBufs 8 a then false
            else match yulLitNat? a with
              | some 0 | some 32 | some 96 => false
              | _ => true
        | some "keccak256", some (.arr #[off, len])
        | some "return", some (.arr #[off, len])
        | some "revert", some (.arr #[off, len]) =>
            !isYulScratchRange off len && !isPrivateLocalBufAddr privateBufs 8 off
        | some "mcopy", some (.arr #[_, src, len]) =>
            !isYulScratchRange src len && !isPrivateLocalBufAddr privateBufs 8 src
        | some "call", some (.arr #[_, _, _, inOff, inLen, _, _])
        | some "callcode", some (.arr #[_, _, _, inOff, inLen, _, _]) =>
            !isYulScratchRange inOff inLen
        | some "delegatecall", some (.arr #[_, _, inOff, inLen, _, _])
        | some "staticcall", some (.arr #[_, _, inOff, inLen, _, _]) =>
            !isYulScratchRange inOff inLen
        | some "create", some (.arr #[_, off, len])
        | some "create2", some (.arr #[_, off, len, _]) =>
            !isYulScratchRange off len
        | some name, _ =>
            ["mload", "keccak256", "return", "revert", "mcopy", "call", "callcode",
              "delegatecall", "staticcall", "create", "create2"].contains name
        | _, _ => false
      own || o.foldl (fun found _ child =>
        found || (child matches .obj _ | .arr _) && yulPersistentReadIn privateBufs fuel child) false
  | _ + 1, _ => false

/-- Transitive inline-assembly persistent memory access across internal helper calls, inlined
linked library calls, and user-defined operators (including value-argument `uint256` / UDVT
arena helpers that have no `_memory_ptr` parameter). -/
private def yulMemoryAccessIn (checkYul : Array String → Nat → Json → Bool)
    (privateBufs : Array String) : Nat → Json → Env → List Nat → Bool
  | 0, _, _, _ => true
  | fuel + 1, .arr xs, env, seen => xs.any (yulMemoryAccessIn checkYul privateBufs fuel · env seen)
  | fuel + 1, j@(.obj o), env, seen =>
      let kind := optStr j "nodeType"
      let checkCalleeIds (tids : List Nat) : Bool :=
        tids.any fun tid =>
          if seen.contains tid then false
          else match env.funs.find? tid with
            | none => true
            | some fn =>
                let fnBody := (field? fn "body").getD Json.null
                let calleeBufs := freshLocalBufferNames fn
                yulMemoryAccessIn checkYul #[] fuel
                  ((field? fn "modifiers").getD Json.null) env (tid :: seen) ||
                yulMemoryAccessIn checkYul calleeBufs fuel fnBody env (tid :: seen)
      let own :=
        if kind == some "InlineAssembly" then
          let ast := (field? j "AST").getD Json.null
          let shadowed := yulDeclaredVarNames 128 ast
          let unshadowed := privateBufs.filter (!shadowed.contains ·)
          checkYul unshadowed 256 ast
        else if kind == some "FunctionCall" && optStr j "kind" == some "functionCall" then
          let callee := (field? j "expression").getD Json.null
          let inlinedCallee := ((field? callee "typeDescriptions").bind (optStr · "typeIdentifier")).any
            fun tid =>
              tid.startsWith "t_function_internal_" ||
                (env.linkedLibrariesMatchSource && tid.startsWith "t_function_delegatecall")
          if !inlinedCallee then false
          else match (field? callee "referencedDeclaration").bind (·.getNat?.toOption) with
            | none => true
            | some id =>
                let targets? : Option (List Nat) :=
                  match env.fnPtrs.find? id with
                  | some (.direct fid) => some [fid]
                  | some (.branch _ tFid fFid) => some [tFid, fFid]
                  | none => (effectCallTarget? env seen callee id).map (fun tid => [tid])
                match targets? with
                | none => true
                | some tids => checkCalleeIds tids
        else if kind == some "BinaryOperation" || kind == some "UnaryOperation" then
          match (field? j "function").bind (·.getNat?.toOption) with
          | none => false
          | some id =>
              let targetId := resolveInContracts env env.linearizedBases.toList id |>.getD id
              checkCalleeIds [targetId]
        else false
      own || o.foldl (fun found _ child =>
        found || (child matches .obj _ | .arr _) &&
          yulMemoryAccessIn checkYul privateBufs fuel child env seen) false
  | _ + 1, _, _, _ => false

/-- `j` may write memory visible outside the call it occurs in: an internal call
    with a by-reference memory argument or receiver whose callee (transitively)
    assigns, deletes or increments through a memory reference, writes memory
    in inline assembly (`yulMemoryWriteIn`), or has modifiers; or any persistent
    inline-assembly memory write (`yulMemoryAccessIn yulPersistentWriteIn`,
    including value-argument arena helpers, inlined linked libraries, and
    user-defined operators). `pure`/`view` callees count: `statefulCallIn`
    does not see these writes. Unresolved callees and function pointers count
    as writing; `seen` cuts recursion. -/
partial def memoryWriteIn (j : Json) (env : Env) (seen : List Nat := []) : Bool :=
  (seen.isEmpty && yulMemoryAccessIn yulPersistentWriteIn #[] 128 j env []) ||
  match j with
  | .arr xs => xs.any (memoryWriteIn · env seen)
  | .obj o =>
      let kind := optStr j "nodeType"
      let op := optStr j "operator" |>.getD ""
      let own :=
        if kind == some "InlineAssembly" then yulMemoryWriteIn ((field? j "AST").getD Json.null)
        else if kind == some "Assignment" then
          ((field? j "leftHandSide").map memoryReferenceIn).getD true
        else if kind == some "UnaryOperation" && ["++", "--", "delete"].contains op then
          ((field? j "subExpression").map memoryReferenceIn).getD true
        else if kind == some "FunctionCall" && optStr j "kind" == some "functionCall" then
          let callee := (field? j "expression").getD Json.null
          let internal := ((field? callee "typeDescriptions").bind (optStr · "typeIdentifier")).any
            (·.startsWith "t_function_internal_")
          let args := match field? j "arguments" with
            | some (.arr xs) => xs
            | _ => #[]
          let receiver := optStr callee "nodeType" == some "MemberAccess" &&
            ((field? callee "expression").map memoryReferenceNode).getD false
          if !internal || !(receiver || args.any memoryReferenceNode) then false
          else match (field? callee "referencedDeclaration").bind (·.getNat?.toOption) with
            | none => true
            | some id =>
              if env.fnPtrs.contains id then true
              else
                match effectCallTarget? env seen callee id with
                | none => true
                | some targetId =>
                  if seen.contains targetId then false
                  else match env.funs.find? targetId with
                    | none => true
                    | some fn =>
                      let hasModifiers := match field? fn "modifiers" with
                        | some (.arr ms) => !ms.isEmpty
                        | _ => false
                      hasModifiers ||
                        memoryWriteIn ((field? fn "body").getD Json.null) env (targetId :: seen)
        else false
      own || o.foldl (fun found _ child => found || memoryWriteIn child env seen) false
  | _ => false

/-- Transitive check for high-level Solidity allocations (`Struct memory` constructors/copies/deletes,
`new` buffers/arrays, inline constant arrays, `abi.encode*`, `bytes.concat`, `string.concat`) that
advance `0x40` at runtime in `solc`. -/
private def solidityAllocatesMemoryIn : Nat → Json → Env → List Nat → Bool
  | 0, _, _, _ => true
  | fuel + 1, .arr xs, env, seen => xs.any (solidityAllocatesMemoryIn fuel · env seen)
  | fuel + 1, j@(.obj o), env, seen =>
      let kind := optStr j "nodeType"
      let tyEndsMem (n : Json) : Bool :=
        ((field? n "typeDescriptions").bind (optStr · "typeString")).any (·.endsWith " memory")
      let checkCalleeIds (tids : List Nat) : Bool :=
        tids.any fun tid =>
          if seen.contains tid then false
          else match env.funs.find? tid with
            | none => true
            | some fn =>
                solidityAllocatesMemoryIn fuel ((field? fn "returnParameters").getD Json.null) env (tid :: seen) ||
                solidityAllocatesMemoryIn fuel ((field? fn "modifiers").getD Json.null) env (tid :: seen) ||
                solidityAllocatesMemoryIn fuel ((field? fn "body").getD Json.null) env (tid :: seen)
      let own :=
        if kind == some "VariableDeclaration" then
          optStr j "storageLocation" == some "memory"
        else if kind == some "TupleExpression" then
          field? j "isInlineArray" == some (.bool true)
        else if kind == some "Assignment" then
          ((field? j "leftHandSide").map tyEndsMem).getD false
        else if kind == some "UnaryOperation" && optStr j "operator" == some "delete" then
          ((field? j "subExpression").map tyEndsMem).getD false
        else if kind == some "FunctionCall" then
          let fcKind := optStr j "kind"
          if fcKind == some "structConstructorCall" || tyEndsMem j then true
          else if fcKind == some "functionCall" then
            let callee := (field? j "expression").getD Json.null
            if optStr callee "nodeType" == some "NewExpression" then true
            else
              let inlinedCallee := ((field? callee "typeDescriptions").bind (optStr · "typeIdentifier")).any
                fun tid =>
                  tid.startsWith "t_function_internal_" ||
                    (env.linkedLibrariesMatchSource && tid.startsWith "t_function_delegatecall")
              if !inlinedCallee then false
              else match (field? callee "referencedDeclaration").bind (·.getNat?.toOption) with
                | none => true
                | some id =>
                    let targets? : Option (List Nat) :=
                      match env.fnPtrs.find? id with
                      | some (.direct fid) => some [fid]
                      | some (.branch _ tFid fFid) => some [tFid, fFid]
                      | none => (effectCallTarget? env seen callee id).map (fun tid => [tid])
                    match targets? with
                    | none => true
                    | some tids => checkCalleeIds tids
          else false
        else if kind == some "BinaryOperation" || kind == some "UnaryOperation" then
          match (field? j "function").bind (·.getNat?.toOption) with
          | none => false
          | some id =>
              let targetId := resolveInContracts env env.linearizedBases.toList id |>.getD id
              checkCalleeIds [targetId]
        else false
      own || o.foldl (fun found _ child =>
        found || (child matches .obj _ | .arr _) &&
          solidityAllocatesMemoryIn fuel child env seen) false
  | _ + 1, _, _, _ => false

/-- Evaluation order between sibling expressions `a` and `b` is observable
    through memory: one may write memory (`memoryWriteIn` or persistent Yul memory)
    that the other reads or also writes, or one advances `0x40` via a high-level
    Solidity memory allocation while the other reads or writes persistent Yul memory.
    solc's order differs between pipelines for binary operands and legacy receivers,
    and the importer fixes one order, so such siblings fail closed. -/
def memoryWriteOrderHazard (a b : Json) (env : Env) : Bool :=
  let yulWrites (x : Json) := yulMemoryAccessIn yulPersistentWriteIn #[] 128 x env []
  let yulReads (x : Json) := yulMemoryAccessIn yulPersistentReadIn #[] 128 x env []
  let memAlloc (x : Json) := solidityAllocatesMemoryIn 128 x env []
  let writes (x : Json) := memoryWriteIn x env
  let reads (x : Json) := memoryReferenceIn x || yulReads x
  (writes a && reads b) || (writes b && reads a) ||
    (yulWrites a && yulWrites b) ||
    (memAlloc a && (yulReads b || yulWrites b)) ||
    (memAlloc b && (yulReads a || yulWrites a))

mutual
/-- A prelude statement that can only continue or revert without modifying the world or rebinding
any name in `keys` (mirrors `SolidityImport.prefixStmt` without importing `Proofs`). -/
def preludePreservesStmt (keys : List String) : Stmt → Bool
  | .letVar name _ | .assignVar name _ => !keys.contains name
  | .ite _ yes no => preludePreserves keys yes && preludePreserves keys no
  | .panic _ => true
  | _ => false

/-- Every statement in `pre` satisfies `preludePreservesStmt keys`. -/
def preludePreserves (keys : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => preludePreservesStmt keys s && preludePreserves keys ss
end

/-- A total scalar leaf read (including `cleanHelperResultExpr` width, sign, and `bool` cleanup
wrappers) whose value is preserved across `pre`. -/
def protectedScalarWord (pre : List Stmt) : Expr → Bool
  | .literal _ => preludePreserves [] pre
  | .localVar name | .param name => preludePreserves [name] pre
  | .bitAnd inner (.literal _) | .signextend (.literal _) inner
  | .logicalNot (.logicalNot inner) => protectedScalarWord pre inner
  | _ => false

/-- A total scalar comparison whose operands are both preserved across `pre`. -/
def protectedComparison (pre : List Stmt) : Expr → Bool
  | .eq a b | .lt a b | .le a b | .gt a b | .ge a b | .slt a b | .sgt a b =>
      protectedScalarWord pre a && protectedScalarWord pre b
  | _ => false

/-- Whether a lowered binary sibling `sibling` is order-independent of an assignment-bearing
operand whose complete lowered prelude is `pre`: `sibling` has no prelude, and is either an
`isOrderIndependentSibling` atom, `Expr.selfBalance` (which an assignment cannot change, and
any call-bearing assignment operand is rejected above in `lowerBinary`), a local read preserved
by `pre`, or a (possibly negated, as for `!=` and signed `<=`/`>=`) `protectedComparison`. -/
def preservesAssignmentSibling (pre : List Stmt) (sibling : Val) : Bool :=
  if !sibling.pre.isEmpty then false
  else match sibling.expr with
    | .localVar name => preludePreserves [name] pre
    | .logicalNot inner => protectedComparison pre inner
    | expr =>
        isOrderIndependentSibling expr || expr matches .selfBalance ||
          protectedComparison pre expr

end Compiler.CompilationModel.SolidityImport.Lowering
