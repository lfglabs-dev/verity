import Lean
import Compiler.SolidityImport.Import
import Compiler.SolidityImport.FoundryRemappings
import Compiler.SolidityImport.Profile
import Compiler.SolidityImport.Report

/-!
Native CLI (`verity-import-check`) for running Solidity import / `collectUnsupported`
compatibility surveys at native speed without Lean's bytecode interpreter (#3042).

Because this executable links `Compiler.SolidityImport.Import` natively, invoking
`importSlice` executes the importer as compiled machine code rather than
through the bytecode interpreter used by `lake env lean`.
-/

namespace Compiler.ImportCheckMain

open Lean Elab Command System
open Compiler.CompilationModel.SolidityImport

/-- Git commit SHA baked into release binaries by `.github/workflows/importer-cli-cache.yml`.
Local builds leave this as `"dev"` and fall back to binary-vs-source mtime checks. -/
def embeddedBuildSha : String := "dev"

structure CliOptions where
  target? : Option String := none
  entry? : Option String := none
  contracts : Array String := #[]
  functions : Array String := #[]
  solc : String := "0.8.34+commit.80d5c536"
  evmVersion : String := "osaka"
  viaIR : Bool := true
  optimizerRuns : Option Nat := some 200
  bytecodeHash : String := "none"
  linkedLibrariesMatchSource : Bool := false
  collectUnsupported : Bool := true
  jsonOutput : Bool := false
  verityRoot? : Option String := none
  showHelp : Bool := false
  showVersion : Bool := false
  deriving Repr

structure DiscoveredContract where
  entry : String
  name : String
  roots : Array (String × Array String)
  /-- Runtime special entrypoints (such as `receive()`, typed `fallback(bytes)`, or
  return-bearing `fallback()`) that whole-contract `solidity_import` rejects. Kept in
  discovery so `verity-import-check` counts them as unsupported instead of silently dropping
  them and reporting `allSupported: true`. -/
  unsupportedSpecialRoots : Array (String × String) := #[]
  deriving Repr

structure ContractSurveyResult where
  entry : String
  contract : String
  roots : Array String
  status : String
  supportedRoots : Nat
  unsupportedRoots : Nat
  messages : Array String
  elapsedMs : Nat
  deriving Repr

private def usageText : String :=
  String.intercalate "\n" [
    "verity-import-check — native Solidity import compatibility survey CLI",
    "",
    "USAGE:",
    "  verity-import-check <file.sol | project-dir> [OPTIONS]",
    "",
    "OPTIONS:",
    "  --entry <rel-path.sol>           Entry Solidity file relative to project dir",
    "  --contract <Name>                Contract name to check (repeatable; default: auto-discover)",
    "  --function <sig>                 Function root e.g. transfer(address,uint256) (repeatable)",
    "  --root <sig>                     Alias for --function",
    "  --solc <version>                 Pinned solc release (default: 0.8.34+commit.80d5c536)",
    "  --evm-version <name>             EVM version (default: osaka)",
    "  --via-ir                         Compile via IR pipeline (default)",
    "  --legacy                         Compile via legacy pipeline (viaIR := false)",
    "  --optimizer-runs <n>             solc optimizer runs (default: 200)",
    "  --no-optimizer                   Disable solc optimizer",
    "  --bytecode-hash <mode>           solc metadata.bytecodeHash (default: none)",
    "  --linked-libraries-match-source  Enable linkedLibrariesMatchSource trust assumption",
    "  --strict                         Fail on first unsupported construct (collectUnsupported := false)",
    "  --json                           Emit machine-readable JSON summary",
    "  --verity-root <dir>              Verity repository root containing lakefile.lean",
    "  --version                        Print binary version and embedded build Git SHA",
    "  -h, --help                       Show this help message"
  ]

private def parseArgs (args : List String) : Except String CliOptions := do
  let rec loop (rest : List String) (opts : CliOptions) : Except String CliOptions := do
    match rest with
    | [] => pure opts
    | "-h" :: xs | "--help" :: xs => loop xs { opts with showHelp := true }
    | "--version" :: xs => loop xs { opts with showVersion := true }
    | "--via-ir" :: xs => loop xs { opts with viaIR := true }
    | "--legacy" :: xs => loop xs { opts with viaIR := false }
    | "--no-optimizer" :: xs => loop xs { opts with optimizerRuns := none }
    | "--linked-libraries-match-source" :: xs =>
      loop xs { opts with linkedLibrariesMatchSource := true }
    | "--strict" :: xs => loop xs { opts with collectUnsupported := false }
    | "--json" :: xs => loop xs { opts with jsonOutput := true }
    | "--entry" :: v :: xs => loop xs { opts with entry? := some v }
    | "--contract" :: v :: xs => loop xs { opts with contracts := opts.contracts.push v }
    | "--function" :: v :: xs | "--root" :: v :: xs =>
      loop xs { opts with functions := opts.functions.push v }
    | "--solc" :: v :: xs => loop xs { opts with solc := v }
    | "--evm-version" :: v :: xs => loop xs { opts with evmVersion := v }
    | "--optimizer-runs" :: v :: xs =>
      match v.toNat? with
      | some n => loop xs { opts with optimizerRuns := some n }
      | none => throw s!"invalid --optimizer-runs value: {v}"
    | "--bytecode-hash" :: v :: xs => loop xs { opts with bytecodeHash := v }
    | "--verity-root" :: v :: xs => loop xs { opts with verityRoot? := some v }
    | flag :: xs =>
      if flag.startsWith "-" then
        throw s!"unknown or incomplete option: {flag}"
      else if opts.target?.isSome then
        throw s!"unexpected extra positional argument: {flag}"
      else
        loop xs { opts with target? := some flag }
  loop args {}

/-- Walk upward from `start` looking for a Verity checkout root (`lakefile.lean`). -/
private def findLakeRootUpward (start : FilePath) : IO (Option FilePath) := do
  let initial ←
    try IO.FS.realPath start
    catch _ => pure start
  let mut cur := initial
  if !(← cur.isDir) then
    match cur.parent with
    | some p => cur := p
    | none => return none
  for _ in [:32] do
    if (← (cur / "lakefile.lean").pathExists) then
      return some cur
    match cur.parent with
    | some p =>
      if p == cur then return none
      cur := p
    | none => return none
  return none

private def resolveVerityRoot (opts : CliOptions) : IO FilePath := do
  if let some explicit := opts.verityRoot? then
    return FilePath.mk explicit
  if let some envRoot ← IO.getEnv "VERITY_ROOT" then
    if !envRoot.isEmpty then
      return FilePath.mk envRoot
  if let some fromCwd ← findLakeRootUpward (← IO.currentDir) then
    return fromCwd
  if let some fromExe ← findLakeRootUpward (← IO.appPath) then
    return fromExe
  return ← IO.currentDir

private def effectiveBuildSha : IO String := do
  match (← IO.getEnv "VERITY_IMPORT_CHECK_BUILD_SHA") with
  | some s => if s.trimAscii.isEmpty then pure embeddedBuildSha else pure s.trimAscii.toString
  | none => pure embeddedBuildSha

private def runGit (cwd : FilePath) (args : Array String) : IO (Option String) := do
  try
    let out ← IO.Process.output { cmd := "git", args, cwd := some cwd }
    if out.exitCode == 0 then
      return some out.stdout.trimAscii.toString
    else
      return none
  catch _ =>
    return none

/-- Warn loudly on `stderr` if local `Compiler/SolidityImport` or `Compiler/CompilationModel`
sources differ from the commit/mtime that built this `verity-import-check` binary. -/
private def checkBinaryStaleness (verityRoot : FilePath) : IO Unit := do
  unless (← (verityRoot / "Compiler/SolidityImport").isDir) do
    return
  let buildSha ← effectiveBuildSha
  -- 1. Uncommitted working-tree edits in importer/model sources
  if let some dirty ← runGit verityRoot
      #["status", "--porcelain", "--", "Compiler/SolidityImport", "Compiler/CompilationModel"] then
    if !dirty.isEmpty then
      IO.eprintln s!"warning: verity-import-check (built at {buildSha}) may be stale: uncommitted local edits exist in Compiler/SolidityImport or Compiler/CompilationModel. Rebuild with `lake build verity-importer-check`."
  -- 2. Embedded release SHA vs HEAD commit diff
  if buildSha != "dev" then
    if let some headSha ← runGit verityRoot #["rev-parse", "HEAD"] then
      if headSha != buildSha then
        match (← runGit verityRoot
            #["diff", "--name-only", buildSha, "HEAD", "--",
              "Compiler/SolidityImport", "Compiler/CompilationModel"]) with
        | some changed =>
          if !changed.isEmpty then
            let fileCount := (changed.splitOn "\n").filter (!·.isEmpty) |>.length
            IO.eprintln s!"warning: verity-import-check is stale: binary was built from {buildSha.take 12} but HEAD is {headSha.take 12} with {fileCount} changed file(s) in Compiler/SolidityImport or Compiler/CompilationModel. Rebuild with `lake build verity-importer-check` or download the latest cache-main asset."
        | none =>
          IO.eprintln s!"warning: verity-import-check may be stale: binary was built from {buildSha.take 12} which could not be compared against HEAD {headSha.take 12}. Rebuild with `lake build verity-importer-check`."
  else
    -- Local dev build: warn if Import.lean was modified after the running binary
    try
      let exeMeta ← (← IO.appPath).metadata
      let impMeta ← (verityRoot / "Compiler/SolidityImport/Import.lean").metadata
      if impMeta.modified > exeMeta.modified then
        IO.eprintln "warning: local verity-import-check binary is older than Compiler/SolidityImport/Import.lean. Rebuild with `lake build verity-importer-check`."
    catch _ =>
      pure ()

private def parseFunctionSig (sig : String) : Except String (String × Array String) := do
  let trimmed := sig.trimAscii.toString
  if !trimmed.endsWith ")" then
    throw s!"invalid function signature (missing closing ')'): {sig}"
  let chars := trimmed.toList.toArray
  let some openIdx := chars.findIdx? (· == '(')
    | throw s!"invalid function signature (expected name(type1,type2)): {sig}"
  let fnName := (String.ofList (chars.extract 0 openIdx).toList).trimAscii.toString
  if fnName.isEmpty then
    throw s!"invalid function signature (empty name): {sig}"
  let innerChars := chars.extract (openIdx + 1) (chars.size - 1)
  let innerTrim := (String.ofList innerChars.toList).trimAscii.toString
  if innerTrim.isEmpty then
    pure (fnName, #[])
  else
    let mut depth : Nat := 0
    let mut cur : Array Char := #[]
    let mut params : Array String := #[]
    for c in innerChars do
      if c == '(' then
        depth := depth + 1
        cur := cur.push c
      else if c == ')' then
        if depth == 0 then
          throw s!"invalid function signature (unbalanced ')'): {sig}"
        depth := depth - 1
        cur := cur.push c
      else if c == ',' && depth == 0 then
        let tok := (String.ofList cur.toList).trimAscii.toString
        if tok.isEmpty then
          throw s!"invalid function signature (empty parameter type): {sig}"
        params := params.push tok
        cur := #[]
      else
        cur := cur.push c
    if depth != 0 then
      throw s!"invalid function signature (unbalanced '('): {sig}"
    let lastTok := (String.ofList cur.toList).trimAscii.toString
    if lastTok.isEmpty then
      throw s!"invalid function signature (empty parameter type): {sig}"
    params := params.push lastTok
    pure (fnName, params)

private def formatRootSig (fn : String) (tys : Array String) : String :=
  s!"{fn}({String.intercalate "," tys.toList})"

private def solcBinaryFor (verityRoot : FilePath) (solcRelease : String) : IO String := do
  let verPrefix := (solcRelease.splitOn "+").headD solcRelease
  let pinned := verityRoot / ".lake/solidity-import" / s!"solc-{verPrefix}"
  if (← pinned.pathExists) then
    return pinned.toString
  return "solc"

private def skipDirNames : List String :=
  ["test", "tests", "script", "scripts", "lib", "node_modules", "out", "cache", ".lake", ".git", "artifacts"]

private partial def collectSolFiles (base dir : FilePath) : IO (Array String) := do
  let mut out : Array String := #[]
  let entries ←
    try dir.readDir
    catch _ => return #[]
  for entry in entries.qsort (·.fileName < ·.fileName) do
    let name := entry.fileName
    if name.startsWith "." then continue
    let md ←
      try entry.path.symlinkMetadata
      catch _ => continue
    if md.type == .dir then
      if skipDirNames.contains name then continue
      out := out ++ (← collectSolFiles base entry.path)
    else if name.endsWith ".sol" then
      let fullStr := entry.path.toString
      let basePrefix := base.toString ++ "/"
      let rel :=
        if fullStr.startsWith basePrefix then (fullStr.drop basePrefix.length).toString
        else name
      out := out.push rel
  return out

/-- Exact Solidity type spelling normalization matching `Compiler.SolidityImport.Import.sourceTypeName`. -/
private def sourceTypeName (typeString : String) : String := Id.run do
  let mut t := typeString.trimAscii.toString
  for pre in ["struct ", "contract ", "enum "] do
    if t.startsWith pre then t := (t.drop pre.length).toString
  for suf in [" storage pointer", " storage ref", " memory", " calldata", " storage"] do
    if t.endsWith suf then t := (t.dropEnd suf.length).toString
  for (inner, repl) in [(" memory[", "["), (" calldata[", "["), (" storage[", "[")] do
    t := t.replace inner repl
  if t == "uint" then t := "uint256"
  else if t == "int" then t := "int256"
  else if t == "address payable" then t := "address"
  return t

private def canonicalTypeFromNodes (typeDesc? typeName? : Option Json) : String :=
  match typeDesc? >>= fun td => (td.getObjValAs? String "typeString").toOption with
  | some ts => sourceTypeName ts
  | none =>
    match typeName? >>= fun tn => (tn.getObjValAs? String "name").toOption with
    | some n => sourceTypeName n
    | none => "uint256"

private def canonicalParamType (paramNode : Json) : String :=
  canonicalTypeFromNodes
    (paramNode.getObjVal? "typeDescriptions").toOption
    (paramNode.getObjVal? "typeName").toOption

private def canonicalTypeNode (typeNode : Json) : String :=
  canonicalTypeFromNodes
    (typeNode.getObjVal? "typeDescriptions").toOption
    (some typeNode)

private partial def publicGetterParamTypes (typeNode : Json) : Array String :=
  match (typeNode.getObjValAs? String "nodeType").toOption with
  | some "Mapping" =>
    let kTy :=
      match (typeNode.getObjVal? "keyType").toOption with
      | some kNode => canonicalTypeNode kNode
      | none => "uint256"
    let rest :=
      match (typeNode.getObjVal? "valueType").toOption with
      | some vNode => publicGetterParamTypes vNode
      | none => #[]
    #[kTy] ++ rest
  | some "ArrayTypeName" =>
    let rest :=
      match (typeNode.getObjVal? "baseType").toOption with
      | some bNode => publicGetterParamTypes bNode
      | none => #[]
    #["uint256"] ++ rest
  | _ => #[]

def discoverContractsFromSources (entry : String) (sources : Json) :
    Option (Array DiscoveredContract) := do
  let entryUnit ← (sources.getObjVal? entry).toOption
  let entryAst ← (entryUnit.getObjVal? "ast").toOption
  let entryNodes ← (entryAst.getObjValAs? (Array Json) "nodes").toOption
  let .obj unitMap := sources | none
  return Id.run do
    let mut defsById : Array (Nat × Json) := #[]
    for (_, unit) in unitMap do
      if let some ast := (unit.getObjVal? "ast").toOption then
        if let some nodes := (ast.getObjValAs? (Array Json) "nodes").toOption then
          for n in nodes do
            if (n.getObjValAs? String "nodeType").toOption == some "ContractDefinition" then
              if let .ok cid := n.getObjValAs? Nat "id" then
                defsById := defsById.push (cid, n)
    let lookupDef (cid : Nat) : Option Json :=
      (defsById.find? (·.1 == cid)).map (·.2)
    let mut result : Array DiscoveredContract := #[]
    for node in entryNodes do
      if (node.getObjValAs? String "nodeType").toOption != some "ContractDefinition" then continue
      if (node.getObjValAs? String "contractKind").toOption != some "contract" then continue
      if (node.getObjValAs? Bool "abstract").toOption == some true then continue
      let some contractName := (node.getObjValAs? String "name").toOption | continue
      let selfId := (node.getObjValAs? Nat "id").toOption
      let baseIds : Array Nat :=
        match (node.getObjValAs? (Array Nat) "linearizedBaseContracts").toOption with
        | some ids => if ids.isEmpty then selfId.toArray else ids
        | none => selfId.toArray
      -- Walk C3 linearized bases (most-derived first) across all source units
      let mut candidates : Array (String × Array String × Bool) := #[]
      let mut unsupportedSpecial : Array (String × String) := #[]
      let mut sawFallback := false
      let mut sawReceive := false
      for cid in baseIds do
        let cdef? := if selfId == some cid then some node else lookupDef cid
        let some cdef := cdef? | continue
        let some subNodes := (cdef.getObjValAs? (Array Json) "nodes").toOption | continue
        for sub in subNodes do
          let nodeType := (sub.getObjValAs? String "nodeType").toOption.getD ""
          if nodeType == "FunctionDefinition" then
            let fnKind := (sub.getObjValAs? String "kind").toOption.getD ""
            -- Constructors are deployment initcode, not runtime dispatch entrypoints.
            if fnKind == "constructor" then continue
            let implFlag := (sub.getObjValAs? Bool "implemented").toOption.getD false
            let hasBody :=
              match (sub.getObjVal? "body").toOption with
              | some b => !b.isNull
              | none => false
            let isImpl := implFlag && hasBody
            let paramNodes :=
              match (sub.getObjVal? "parameters").toOption >>= fun p =>
                  (p.getObjValAs? (Array Json) "parameters").toOption with
              | some ps => ps
              | none => #[]
            let retNodes :=
              match (sub.getObjVal? "returnParameters").toOption >>= fun p =>
                  (p.getObjValAs? (Array Json) "parameters").toOption with
              | some ps => ps
              | none => #[]
            let tys := paramNodes.map canonicalParamType
            if fnKind == "receive" then
              if isImpl && !sawReceive then
                sawReceive := true
                unsupportedSpecial := unsupportedSpecial.push
                  ("receive()", "receive() entrypoints are outside this slice")
              continue
            if fnKind == "fallback" then
              if !isImpl || sawFallback then continue
              sawFallback := true
              if !paramNodes.isEmpty then
                unsupportedSpecial := unsupportedSpecial.push
                  (formatRootSig "fallback" tys, "only a parameterless fallback() is supported")
              else if !retNodes.isEmpty then
                unsupportedSpecial := unsupportedSpecial.push
                  ("fallback()", "a fallback() with declared returns is outside this slice")
              else
                candidates := candidates.push ("fallback", #[], true)
              continue
            if fnKind != "function" then
              let sig := s!"{fnKind}()"
              if isImpl && !unsupportedSpecial.any (·.1 == sig) then
                unsupportedSpecial := unsupportedSpecial.push
                  (sig, s!"{fnKind} entrypoints are outside this slice")
              continue
            let vis := (sub.getObjValAs? String "visibility").toOption.getD ""
            if vis != "public" && vis != "external" then continue
            let some fnName := (sub.getObjValAs? String "name").toOption | continue
            if fnName.isEmpty then continue
            match candidates.findIdx? (fun (n, ts, _) => n == fnName && ts == tys) with
            | none => candidates := candidates.push (fnName, tys, isImpl)
            | some idx =>
              if !candidates[idx]!.2.2 && isImpl then
                candidates := candidates.set! idx (fnName, tys, true)
          else if nodeType == "VariableDeclaration" then
            if (sub.getObjValAs? Bool "stateVariable").toOption != some true then continue
            if (sub.getObjValAs? String "visibility").toOption != some "public" then continue
            let some varName := (sub.getObjValAs? String "name").toOption | continue
            if varName.isEmpty then continue
            let tys :=
              match (sub.getObjVal? "typeName").toOption with
              | some tn => publicGetterParamTypes tn
              | none => #[]
            match candidates.findIdx? (fun (n, ts, _) => n == varName && ts == tys) with
            | none => candidates := candidates.push (varName, tys, true)
            | some idx =>
              if !candidates[idx]!.2.2 then
                candidates := candidates.set! idx (varName, tys, true)
      let roots := candidates.filterMap fun (n, ts, isImpl) =>
        if isImpl then some (n, ts) else none
      if !roots.isEmpty || !unsupportedSpecial.isEmpty then
        result := result.push
          { entry, name := contractName, roots, unsupportedSpecialRoots := unsupportedSpecial }
    return result

private def splitRemappingPair? (line : String) : Option (String × String) :=
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty || trimmed.startsWith "#" || trimmed.startsWith "//" then none
  else
    match trimmed.splitOn "=" with
    | lhs :: rest =>
      let k := lhs.trimAscii.toString
      let v := (String.intercalate "=" rest).trimAscii.toString
      if rest.isEmpty || k.isEmpty || v.isEmpty then none
      else some (k, v)
    | [] => none

private def hasSolidityProjectMarker (dir : FilePath) : IO Bool := do
  if (← (dir / "foundry.toml").pathExists) then return true
  if (← (dir / "remappings.txt").pathExists) then return true
  for hc in ["hardhat.config.ts", "hardhat.config.js", "hardhat.config.cjs", "hardhat.config.mjs"] do
    if (← (dir / hc).pathExists) then return true
  if (← (dir / "lib").isDir) && ((← (dir / "src").isDir) || (← (dir / "contracts").isDir)) then
    return true
  return false

/-- Infer the enclosing Foundry/Hardhat project root when given a single `.sol` file path. -/
private def inferProjectRootForSolFile (verityRoot solPath : FilePath) : IO (FilePath × String) := do
  let verityReal ←
    try IO.FS.realPath verityRoot
    catch _ => pure verityRoot
  let defaultParent := solPath.parent.getD (FilePath.mk ".")
  let defaultName := solPath.fileName.getD solPath.toString
  let mut cur := defaultParent
  for _ in [:32] do
    if cur == verityReal && defaultParent != verityReal then
      break
    if (← hasSolidityProjectMarker cur) then
      let prefixStr := cur.toString ++ "/"
      if solPath.toString.startsWith prefixStr then
        return (cur, (solPath.toString.drop prefixStr.length).toString)
    match cur.parent with
    | some p =>
      if p == cur then break
      cur := p
    | none => break
  return (defaultParent, defaultName)

/-- Use `solc --standard-json` to discover contracts and their public/external functions
in `projectRoot / entry`. -/
private def discoverContracts (verityRoot projectRoot : FilePath) (entry : String)
    (opts : CliOptions) : IO (Except String (Array DiscoveredContract)) := do
  let solcCmd ← solcBinaryFor verityRoot opts.solc
  let mut remaps : Array String := #[]
  try
    let tree ← readRemapRoot projectRoot
    let mut explicit : Array (String × String) := #[]
    let rootRemapFile := projectRoot / "remappings.txt"
    if (← rootRemapFile.pathExists) then
      let txt ← IO.FS.readFile rootRemapFile
      for line in txt.splitOn "\n" do
        if let some pair := splitRemappingPair? line then
          unless explicit.any (·.1 == pair.1) do
            explicit := explicit.push pair
    if let some toml := tree.foundryToml then
      let keys := FoundryRemap.parseFoundryToml toml (strict := false)
      for raw in keys.remappings.getD [] do
        if let some pair := splitRemappingPair? raw then
          unless explicit.any (·.1 == pair.1) do
            explicit := explicit.push pair
    let inferred := inferFoundryRemappings tree explicit
    for (k, v) in inferred.explicit do
      remaps := remaps.push s!"{k}={v}"
    for r in inferred.remappings do
      remaps := remaps.push s!"{r.name}={r.path}"
  catch _ =>
    remaps := #[]
  let entryPath := projectRoot / entry
  let content ←
    try IO.FS.readFile entryPath
    catch e => return .error s!"failed to read {entryPath}: {e}"
  let settingsObj := Json.mkObj [
    ("remappings", toJson remaps),
    ("outputSelection", Json.mkObj [
      ("*", Json.mkObj [("", toJson #["ast"])])
    ])
  ]
  let inputJson := Json.mkObj [
    ("language", Json.str "Solidity"),
    ("sources", Json.mkObj [(entry, Json.mkObj [("content", Json.str content)])]),
    ("settings", settingsObj)
  ]
  let child ← IO.Process.spawn {
    cmd := solcCmd
    args := #["--standard-json", "--base-path", projectRoot.toString, "--allow-paths", projectRoot.toString]
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let (stdin, child) ← child.takeStdin
  stdin.putStr inputJson.compress
  stdin.flush
  drop stdin
  let stdout ← child.stdout.readToEnd
  let stderr ← child.stderr.readToEnd
  let rc ← child.wait
  if rc != 0 then
    return .error s!"solc discovery failed (exit {rc}): {stderr}"
  let parsed ←
    match Json.parse stdout with
    | .ok j => pure j
    | .error e => return .error s!"solc discovery returned invalid JSON: {e}"
  if let .ok errs := parsed.getObjValAs? (Array Json) "errors" then
    let fatal := errs.filter fun e => (e.getObjValAs? String "severity").toOption == some "error"
    if !fatal.isEmpty then
      let msgs := fatal.toList.filterMap fun e => (e.getObjValAs? String "formattedMessage").toOption
      return .error s!"solc compile error for {entry}:\n{String.intercalate "\n" msgs}"
  match (parsed.getObjVal? "sources").toOption >>= discoverContractsFromSources entry with
  | some found => return .ok found
  | none => return .error s!"solc discovery did not emit an AST for {entry}"
where
  drop {α : Type} (_ : α) : IO Unit := pure ()

/-- Partition roots into minimal collision-free slices so overloaded functions
(`foo(uint256)` and `foo(uint256,uint256)`) never collide inside one `importSlice` call. -/
private def partitionOverloadBatches (roots : Array (String × Array String)) :
    Array (Array (String × Array String)) := Id.run do
  let mut batches : Array (Array (String × Array String)) := #[]
  for (fn, tys) in roots do
    match batches.findIdx? (fun b => !b.any (fun (existing, _) => existing == fn)) with
    | some idx =>
      batches := batches.set! idx (batches[idx]!.push (fn, tys))
    | none =>
      batches := batches.push #[(fn, tys)]
  return batches

private def runSingleSlice (env : Environment) (verityRoot projectRoot : FilePath)
    (entry contract : String) (roots : Array (String × Array String))
    (opts : CliOptions) : IO ContractSurveyResult := do
  let t0 ← IO.monoMsNow
  let rootSigs := roots.map fun (f, ts) => formatRootSig f ts
  let profile : Profile := {
    solc := opts.solc
    evmVersion := opts.evmVersion
    viaIR := opts.viaIR
    optimizerRuns := opts.optimizerRuns
    bytecodeHash := opts.bytecodeHash
    collectUnsupported := opts.collectUnsupported
    linkedLibrariesMatchSource := opts.linkedLibrariesMatchSource
  }
  let ctx : Command.Context := {
    fileName := (verityRoot / "lakefile.lean").toString
    fileMap := FileMap.ofString ""
    snap? := none
    cancelTk? := none
  }
  let st : Command.State := Command.mkState env {} {}
  let action : CommandElabM (Compiler.CompilationModel.CompilationModel × ImportReport) :=
    liftTermElabM <| importSlice verityRoot projectRoot entry contract roots profile
  let outcome ← (action.run ctx).run st |>.toIO'
  let elapsedMs := (← IO.monoMsNow) - t0
  match outcome with
  | .error e =>
    let errStr ← e.toMessageData.toString
    return {
      entry, contract, roots := rootSigs, status := "error",
      supportedRoots := 0, unsupportedRoots := roots.size,
      messages := #[errStr], elapsedMs
    }
  | .ok ((model, report), finalSt) =>
    let mut msgs : Array String := #[]
    let mut sawError := false
    for m in finalSt.messages.toList do
      let txt ← m.toString
      msgs := msgs.push txt
      if m.severity == .error then sawError := true
    if sawError then
      return {
        entry, contract, roots := rootSigs, status := "error",
        supportedRoots := 0, unsupportedRoots := roots.size,
        messages := msgs, elapsedMs
      }
    else if report.hasUnsupported then
      let unsupported := report.functions.filter (!·.unsupported.isEmpty)
      let header := s!"collectUnsupported: {unsupported.length} of {report.functions.length} " ++
        "roots unsupported; no model, theorem or accessor is emitted, and an unsupported " ++
        "root proves nothing"
      let lines := header :: unsupported.map FunctionStatus.toText
      let unsup := unsupported.length
      let sup := roots.size - min unsup roots.size
      return {
        entry, contract, roots := rootSigs, status := "unsupported",
        supportedRoots := sup, unsupportedRoots := unsup,
        messages := msgs.push (String.intercalate "\n" lines), elapsedMs
      }
    else
      for fn in model.functions do
        if [`model, `report, `sourceDigest, `covered].contains (Name.mkSimple fn.name) then
          return {
            entry, contract, roots := rootSigs, status := "error",
            supportedRoots := 0, unsupportedRoots := roots.size,
            messages := msgs.push s!"imported function {fn.name} collides with the generated {fn.name}",
            elapsedMs
          }
      unless modelImportCovered model do
        return {
          entry, contract, roots := rootSigs, status := "error",
          supportedRoots := 0, unsupportedRoots := roots.size,
          messages := msgs.push "imported model failed modelImportCovered check",
          elapsedMs
        }
      return {
        entry, contract, roots := rootSigs, status := "supported",
        supportedRoots := roots.size, unsupportedRoots := 0,
        messages := msgs, elapsedMs
      }

def mergeUnsupportedSpecialRoots (r : ContractSurveyResult)
    (special : Array (String × String)) : ContractSurveyResult :=
  if special.isEmpty then r
  else
    let extraSigs := special.map (·.1)
    let extraMsgs := special.map fun (sig, reason) =>
      s!"status {sig} unsupported: {reason}"
    let status := if r.status == "error" then "error" else "unsupported"
    { r with
      roots := r.roots ++ extraSigs
      status
      unsupportedRoots := r.unsupportedRoots + special.size
      messages := r.messages ++ extraMsgs }

private def runSingleSurvey (env : Environment) (verityRoot projectRoot : FilePath)
    (entry contract : String) (roots : Array (String × Array String))
    (unsupportedSpecial : Array (String × String))
    (opts : CliOptions) (partitionOverloads : Bool) : IO ContractSurveyResult := do
  if roots.isEmpty && !unsupportedSpecial.isEmpty then
    return mergeUnsupportedSpecialRoots
      { entry, contract, roots := #[], status := "unsupported",
        supportedRoots := 0, unsupportedRoots := 0, messages := #[], elapsedMs := 0 }
      unsupportedSpecial
  let batches :=
    if partitionOverloads then partitionOverloadBatches roots
    else #[roots]
  let base ←
    if batches.size ≤ 1 then
      runSingleSlice env verityRoot projectRoot entry contract roots opts
    else do
      let rootSigs := roots.map fun (f, ts) => formatRootSig f ts
      let mut sup := 0
      let mut unsup := 0
      let mut elapsed := 0
      let mut sawError := false
      let mut msgs : Array String := #[]
      for batch in batches do
        let bRes ← runSingleSlice env verityRoot projectRoot entry contract batch opts
        sup := sup + bRes.supportedRoots
        unsup := unsup + bRes.unsupportedRoots
        elapsed := elapsed + bRes.elapsedMs
        if bRes.status == "error" then sawError := true
        msgs := msgs ++ bRes.messages
      let status :=
        if sawError then "error"
        else if unsup > 0 then "unsupported"
        else "supported"
      pure {
        entry, contract, roots := rootSigs, status,
        supportedRoots := sup, unsupportedRoots := unsup,
        messages := msgs, elapsedMs := elapsed
      }
  return mergeUnsupportedSpecialRoots base unsupportedSpecial

private def resultToJson (r : ContractSurveyResult) : Json :=
  Json.mkObj [
    ("entry", Json.str r.entry),
    ("contract", Json.str r.contract),
    ("roots", toJson r.roots),
    ("status", Json.str r.status),
    ("supportedRoots", toJson r.supportedRoots),
    ("unsupportedRoots", toJson r.unsupportedRoots),
    ("elapsedMs", toJson r.elapsedMs),
    ("messages", toJson r.messages)
  ]

private def stripLeanComments (text : String) : String := Id.run do
  let chars := text.toList.toArray
  let n := chars.size
  let mut i := 0
  let mut depth : Nat := 0
  let mut inLineComment := false
  let mut out : Array Char := #[]
  while i < n do
    let c := chars[i]!
    let next? := if i + 1 < n then some chars[i + 1]! else none
    if inLineComment then
      if c == '\n' then
        inLineComment := false
        out := out.push '\n'
      i := i + 1
    else if depth > 0 then
      if c == '/' && next? == some '-' then
        depth := depth + 1
        i := i + 2
      else if c == '-' && next? == some '/' then
        depth := depth - 1
        i := i + 2
      else
        if c == '\n' then out := out.push '\n'
        i := i + 1
    else
      if c == '-' && next? == some '-' then
        inLineComment := true
        i := i + 2
      else if c == '/' && next? == some '-' then
        depth := 1
        i := i + 2
      else
        out := out.push c
        i := i + 1
  return String.ofList out.toList

private def parseHeaderImports (text : String) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for line in (stripLeanComments text).splitOn "\n" do
    let mut toks := (line.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    while toks.head? == some "public" || toks.head? == some "meta" do
      toks := toks.tail!
    if toks.head? == some "import" then
      toks := toks.tail!
      if toks.head? == some "all" then
        toks := toks.tail!
      for tok in toks do
        out := out.push tok.toName
  return out

private def moduleRelPath (mod : Name) (ext : String) : String :=
  "/".intercalate (mod.components.map (·.toString (escape := false))) ++ "." ++ ext

/-- Build an `Environment` whose `header.moduleData` records the exact Verity-local import
closure of `Compiler.SolidityImport.Import` directly from `.lean` source headers, so
`verity-import-check` works on cold checkouts (e.g. `cache-main` binaries or `--mappings-only`
before `.lake/build/lib/lean/*.olean` or an `elan` sysroot exist on disk). -/
private def withImporterEnv (verityRoot : FilePath) (k : Environment → IO α) :
    IO (Except String α) := do
  try
    let val ← IO.FS.withTempDir fun stubDir => do
      let mut seen : NameSet := {}
      let mut stack : Array Name := #[`Compiler.SolidityImport.Import]
      let mut graph : Array (Name × Array Name) := #[]
      while !stack.isEmpty do
        let mod := stack.back!
        stack := stack.pop
        if seen.contains mod then continue
        seen := seen.insert mod
        let srcPath := verityRoot / moduleRelPath mod "lean"
        if (← srcPath.pathExists) then
          let srcText ← IO.FS.readFile srcPath
          let mut localImps : Array Name := #[]
          for imp in parseHeaderImports srcText do
            if !localImps.contains imp then
              if (← (verityRoot / moduleRelPath imp "lean").pathExists) then
                localImps := localImps.push imp
          graph := graph.push (mod, localImps)
          for imp in localImps do
            if !seen.contains imp then
              stack := stack.push imp
      for (mod, localImps) in graph do
        let oleanPath := stubDir / moduleRelPath mod "olean"
        if let some parent := oleanPath.parent then
          IO.FS.createDirAll parent
        let stubData : ModuleData := {
          isModule := false
          imports := localImps.map fun m => { module := m }
          constNames := #[]
          constants := #[]
          extraConstNames := #[]
          entries := #[]
        }
        -- The 4.37 import conflict check reads both prefix trees even for an empty header.
        Lean.saveModuleDataParts mod #[(oleanPath, stubData)]
      let prevSearchPath ← Lean.searchPathRef.get
      -- Only the header import needs stubs. The survey resolves the active importer
      -- sources with Lean.findOLean and must never see a synthetic Import.olean.
      let env ← try
        Lean.searchPathRef.set [stubDir]
        Lean.importModules #[{ module := `Compiler.SolidityImport.Import }] {} (loadExts := false)
      finally
        Lean.searchPathRef.set prevSearchPath
      k env
    return .ok val
  catch e =>
    return .error (toString e)

private def emitCliError (jsonOutput : Bool) (msg : String) (showUsage : Bool := false) : IO UInt32 := do
  IO.eprintln s!"error: {msg}"
  if showUsage then
    IO.eprintln usageText
  if jsonOutput then
    let payload := Json.mkObj [
      ("error", Json.str msg),
      ("allSupported", Json.bool false)
    ]
    IO.println payload.pretty
  return 2

def runCli (args : List String) : IO UInt32 := do
  let wantJson := args.contains "--json"
  let opts ←
    match parseArgs args with
    | .ok o => pure o
    | .error e =>
      return ← emitCliError wantJson e (showUsage := true)
  if opts.showHelp then
    IO.println usageText
    return 0
  let buildSha ← effectiveBuildSha
  if opts.showVersion then
    IO.println s!"verity-import-check {buildSha}"
    return 0
  let some rawTarget := opts.target? | do
    return ← emitCliError opts.jsonOutput
      "missing target (.sol file or Foundry/Hardhat project directory)" (showUsage := true)
  let verityRoot ← resolveVerityRoot opts
  if !(← (verityRoot / "lakefile.lean").pathExists) ||
     !(← (verityRoot / "Compiler/SolidityImport/Import.lean").pathExists) then
    return ← emitCliError opts.jsonOutput
      s!"Verity checkout root not found at '{verityRoot}' (pass --verity-root <dir> or set VERITY_ROOT)"
  checkBinaryStaleness verityRoot
  let targetPath ←
    match (← (IO.FS.realPath (FilePath.mk rawTarget)).toBaseIO) with
    | .ok p => pure p
    | .error _ =>
      return ← emitCliError opts.jsonOutput s!"target not found: {rawTarget}"
  let (projectRoot, entryFiles) ←
    if (← targetPath.isDir) then
      match opts.entry? with
      | some e => pure (targetPath, #[e])
      | none =>
        let srcDir := targetPath / "src"
        let contractsDir := targetPath / "contracts"
        let files ←
          if (← srcDir.isDir) then collectSolFiles targetPath srcDir
          else if (← contractsDir.isDir) then collectSolFiles targetPath contractsDir
          else collectSolFiles targetPath targetPath
        pure (targetPath, files)
    else
      let (projRoot, relEntry) ← inferProjectRootForSolFile verityRoot targetPath
      pure (projRoot, #[relEntry])
  if entryFiles.isEmpty then
    return ← emitCliError opts.jsonOutput s!"no .sol files found under {targetPath}"
  let explicitRoots ←
    match opts.functions.mapM parseFunctionSig with
    | .ok rs => pure rs
    | .error e =>
      return ← emitCliError opts.jsonOutput e
  -- Build worklist of (entry, contract, roots)
  let mut targets : Array DiscoveredContract := #[]
  if !opts.contracts.isEmpty && !explicitRoots.isEmpty && entryFiles.size == 1 then
    for c in opts.contracts do
      targets := targets.push { entry := entryFiles[0]!, name := c, roots := explicitRoots }
  else
    for entry in entryFiles do
      match (← discoverContracts verityRoot projectRoot entry opts) with
      | .error e =>
        IO.eprintln s!"warning: skipping {entry}: {e}"
      | .ok found =>
        for dc in found do
          if !opts.contracts.isEmpty && !opts.contracts.contains dc.name then continue
          let roots := if explicitRoots.isEmpty then dc.roots else explicitRoots
          let special := if explicitRoots.isEmpty then dc.unsupportedSpecialRoots else #[]
          targets := targets.push { dc with roots, unsupportedSpecialRoots := special }
  if targets.isEmpty then
    return ← emitCliError opts.jsonOutput "no matching contracts with public/external functions found"
  let surveyOutcome ← withImporterEnv verityRoot fun env => do
    let totalStart ← IO.monoMsNow
    let mut results : Array ContractSurveyResult := #[]
    let mut allSupported := true
    for t in targets do
      let r ← runSingleSurvey env verityRoot projectRoot t.entry t.name t.roots
        t.unsupportedSpecialRoots opts explicitRoots.isEmpty
      if r.status != "supported" then allSupported := false
      results := results.push r
    let totalMs := (← IO.monoMsNow) - totalStart
    return (results, allSupported, totalMs)
  let (results, allSupported, totalMs) ←
    match surveyOutcome with
    | .ok res => pure res
    | .error e =>
      return ← emitCliError opts.jsonOutput s!"failed to initialize importer environment: {e}"
  if opts.jsonOutput then
    let payload := Json.mkObj [
      ("buildSha", Json.str buildSha),
      ("projectRoot", Json.str projectRoot.toString),
      ("totalElapsedMs", toJson totalMs),
      ("allSupported", toJson allSupported),
      ("results", Json.arr (results.map resultToJson))
    ]
    IO.println payload.pretty
  else
    for r in results do
      IO.println s!"[{r.status}] {r.entry} :: {r.contract} ({r.supportedRoots}/{r.roots.size} roots supported, {r.elapsedMs}ms)"
      for m in r.messages do
        IO.println m
    IO.println s!"Total: {results.size} contract(s) surveyed in {totalMs}ms"
  return if allSupported then 0 else 1

end Compiler.ImportCheckMain

def main (args : List String) : IO UInt32 :=
  Compiler.ImportCheckMain.runCli args
