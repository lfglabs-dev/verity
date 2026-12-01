import Lean
import Compiler.SolidityImport.Import
import Compiler.SolidityImport.FoundryRemappings
import Compiler.SolidityImport.Profile
import Compiler.SolidityImport.Report

/-!
Native CLI (`verity-import-check`) for running Solidity import / `collectUnsupported`
compatibility surveys at native speed without Lean's bytecode interpreter (#3042).

Because this executable links `Compiler.SolidityImport.Import` natively, invoking
`elabSolidityImport` executes the importer as compiled machine code rather than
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
  remappings : Array String := #[]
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
    "  --remapping <from=to>            Extra solc remapping for discovery (repeatable)",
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
    | "--remapping" :: v :: xs => loop xs { opts with remappings := opts.remappings.push v }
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
  let parts := trimmed.splitOn "("
  match parts with
  | [namePart, rest] =>
    let fnName := namePart.trimAscii.toString
    if fnName.isEmpty then
      throw s!"invalid function signature (empty name): {sig}"
    if !rest.endsWith ")" then
      throw s!"invalid function signature (missing closing ')'): {sig}"
    let inner := (rest.dropEnd 1).toString.trimAscii.toString
    if inner.isEmpty then
      pure (fnName, #[])
    else
      let params := (inner.splitOn ",").toArray.map (·.trimAscii.toString)
      pure (fnName, params)
  | _ => throw s!"invalid function signature (expected name(type1,type2)): {sig}"

private def formatRootSig (fn : String) (tys : Array String) : String :=
  s!"{fn}({String.intercalate "," tys.toList})"

private def buildImportSyntax (projectRoot : FilePath) (entry contract : String)
    (roots : Array (String × Array String)) (opts : CliOptions) : CommandElabM Syntax := do
  let aliasId := mkIdent `__survey
  let rootLit := Syntax.mkStrLit projectRoot.toString
  let entryLit := Syntax.mkStrLit entry
  let contractId := mkIdent (Name.mkSimple contract)
  let solcLit := Syntax.mkStrLit opts.solc
  let evmLit := Syntax.mkStrLit opts.evmVersion
  let hashLit := Syntax.mkStrLit opts.bytecodeHash
  let viaIRTerm : Term ← if opts.viaIR then `(true) else `(false)
  let optRunsTerm : Term ← match opts.optimizerRuns with
    | some n => `(some $(Syntax.mkNumLit (toString n)))
    | none => `(none)
  let collectTerm : Term ← if opts.collectUnsupported then `(true) else `(false)
  let linkedTerm : Term ← if opts.linkedLibrariesMatchSource then `(true) else `(false)
  let profTerm : Term ←
    `({ solc := $solcLit, evmVersion := $evmLit, viaIR := $viaIRTerm,
        optimizerRuns := $optRunsTerm, bytecodeHash := $hashLit,
        collectUnsupported := $collectTerm,
        linkedLibrariesMatchSource := $linkedTerm })
  let rootStxs : Array (TSyntax ``solidityRoot) ← roots.mapM fun (fn, tys) => do
    let fnId := mkIdent (Name.mkSimple fn)
    let tyIds := tys.map fun t => mkIdent (Name.mkSimple t)
    `(solidityRoot| function $fnId ( $tyIds,* ))
  `(command| solidity_import $aliasId from $rootLit entry $entryLit using $profTerm contract $contractId $rootStxs*)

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

private def canonicalParamType (paramNode : Json) : String :=
  let typeDesc := (paramNode.getObjVal? "typeDescriptions").toOption
  let typeName := (paramNode.getObjVal? "typeName").toOption
  -- Prefer concise Solidity source typeName when available, else typeString
  let fromTypeName :=
    match typeName with
    | some tn =>
      match (tn.getObjValAs? String "name").toOption with
      | some n => some n
      | none =>
        match (tn.getObjValAs? String "pathNode").toOption with
        | some _ => none
        | none => none
    | none => none
  let raw :=
    match fromTypeName with
    | some n => n
    | none =>
      match typeDesc >>= fun td => (td.getObjValAs? String "typeString").toOption with
      | some ts =>
        -- Strip storage location suffixes and "struct "/"contract "/"enum " prefixes
        let s := ts
        let s := if s.startsWith "struct " then (s.drop 7).toString else s
        let s := if s.startsWith "contract " then (s.drop 9).toString else s
        let s := if s.startsWith "enum " then (s.drop 5).toString else s
        let s := (s.splitOn " ").headD s
        s
      | none => "uint256"
  if raw == "uint" then "uint256"
  else if raw == "int" then "int256"
  else raw

private def discoverContractsFromAst (entry : String) (ast : Json) : Array DiscoveredContract := Id.run do
  let mut result : Array DiscoveredContract := #[]
  let some nodes := (ast.getObjValAs? (Array Json) "nodes").toOption | return #[]
  for node in nodes do
    if (node.getObjValAs? String "nodeType").toOption != some "ContractDefinition" then continue
    if (node.getObjValAs? String "contractKind").toOption != some "contract" then continue
    if (node.getObjValAs? Bool "abstract").toOption == some true then continue
    let some contractName := (node.getObjValAs? String "name").toOption | continue
    let some subNodes := (node.getObjValAs? (Array Json) "nodes").toOption | continue
    let mut roots : Array (String × Array String) := #[]
    for sub in subNodes do
      if (sub.getObjValAs? String "nodeType").toOption != some "FunctionDefinition" then continue
      if (sub.getObjValAs? String "kind").toOption != some "function" then continue
      if (sub.getObjValAs? Bool "implemented").toOption != some true then continue
      let vis := (sub.getObjValAs? String "visibility").toOption.getD ""
      if vis != "public" && vis != "external" then continue
      let some fnName := (sub.getObjValAs? String "name").toOption | continue
      if fnName.isEmpty then continue
      let paramNodes :=
        match (sub.getObjVal? "parameters").toOption >>= fun p =>
            (p.getObjValAs? (Array Json) "parameters").toOption with
        | some ps => ps
        | none => #[]
      let tys := paramNodes.map canonicalParamType
      roots := roots.push (fnName, tys)
    if !roots.isEmpty then
      result := result.push { entry, name := contractName, roots }
  return result

private def splitRemappingPair? (line : String) : Option (String × String) :=
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then none
  else
    match trimmed.splitOn "=" with
    | lhs :: rest =>
      if rest.isEmpty then none
      else some (lhs.trimAscii.toString, (String.intercalate "=" rest).trimAscii.toString)
    | [] => none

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
          explicit := explicit.push pair
    if let some toml := tree.foundryToml then
      let keys := FoundryRemap.parseFoundryToml toml (strict := false)
      for raw in keys.remappings.getD [] do
        if let some pair := splitRemappingPair? raw then
          explicit := explicit.push pair
    for raw in opts.remappings do
      if let some pair := splitRemappingPair? raw then
        explicit := explicit.push pair
    let inferred := inferFoundryRemappings tree explicit
    for (k, v) in inferred.explicit do
      remaps := remaps.push s!"{k}={v}"
    for r in inferred.remappings do
      remaps := remaps.push s!"{r.name}={r.path}"
  catch _ =>
    remaps := opts.remappings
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
  match (parsed.getObjVal? "sources").toOption >>= fun s => (s.getObjVal? entry).toOption >>= fun f => (f.getObjVal? "ast").toOption with
  | some ast => return .ok (discoverContractsFromAst entry ast)
  | none => return .error s!"solc discovery did not emit an AST for {entry}"
where
  drop {α : Type} (_ : α) : IO Unit := pure ()

private def runSingleSurvey (env : Environment) (verityRoot projectRoot : FilePath)
    (entry contract : String) (roots : Array (String × Array String))
    (opts : CliOptions) : IO ContractSurveyResult := do
  let t0 ← IO.monoMsNow
  let rootSigs := roots.map fun (f, ts) => formatRootSig f ts
  let ctx : Command.Context := {
    fileName := (verityRoot / "lakefile.lean").toString
    fileMap := FileMap.ofString ""
    snap? := none
    cancelTk? := none
  }
  let st : Command.State := Command.mkState env {} {}
  let action : CommandElabM Unit := do
    let stx ← buildImportSyntax projectRoot entry contract roots opts
    elabSolidityImport stx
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
  | .ok (_, finalSt) =>
    let mut msgs : Array String := #[]
    let mut sawError := false
    let mut sawCollectUnsupported := false
    for m in finalSt.messages.toList do
      let txt ← m.toString
      msgs := msgs.push txt
      if m.severity == .error then sawError := true
      if (txt.splitOn "collectUnsupported:").length > 1 then sawCollectUnsupported := true
    if sawError then
      return {
        entry, contract, roots := rootSigs, status := "error",
        supportedRoots := 0, unsupportedRoots := roots.size,
        messages := msgs, elapsedMs
      }
    else if sawCollectUnsupported then
      -- Parse "collectUnsupported: K of N roots unsupported" when present
      let mut unsup := roots.size
      for m in msgs do
        if let some idx := (m.splitOn "collectUnsupported: ").tail? then
          if let some head := idx.head? then
            if let some n := (head.splitOn " ").headD "" |>.toNat? then
              unsup := n
      let sup := roots.size - min unsup roots.size
      return {
        entry, contract, roots := rootSigs, status := "unsupported",
        supportedRoots := sup, unsupportedRoots := unsup,
        messages := msgs, elapsedMs
      }
    else
      return {
        entry, contract, roots := rootSigs, status := "supported",
        supportedRoots := roots.size, unsupportedRoots := 0,
        messages := msgs, elapsedMs
      }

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

private def initImporterEnv (verityRoot : FilePath) : IO Environment := do
  let sysroot ← Lean.findSysroot
  let mut searchPaths : System.SearchPath := [verityRoot / ".lake/build/lib/lean"]
  let pkgsDir := verityRoot / ".lake/packages"
  if (← pkgsDir.isDir) then
    for entry in (← pkgsDir.readDir) do
      let libDir := entry.path / ".lake/build/lib/lean"
      if (← libDir.isDir) then
        searchPaths := searchPaths ++ [libDir]
  Lean.initSearchPath sysroot searchPaths
  Lean.importModules #[{ module := `Compiler.SolidityImport.Import }] {} (loadExts := true)

def runCli (args : List String) : IO UInt32 := do
  let opts ←
    match parseArgs args with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"error: {e}"
      IO.eprintln usageText
      return 2
  if opts.showHelp then
    IO.println usageText
    return 0
  let buildSha ← effectiveBuildSha
  if opts.showVersion then
    IO.println s!"verity-import-check {buildSha}"
    return 0
  let some rawTarget := opts.target? | do
    IO.eprintln "error: missing target (.sol file or Foundry/Hardhat project directory)"
    IO.eprintln usageText
    return 2
  let verityRoot ← resolveVerityRoot opts
  checkBinaryStaleness verityRoot
  let targetPath ←
    match (← (IO.FS.realPath (FilePath.mk rawTarget)).toBaseIO) with
    | .ok p => pure p
    | .error _ =>
      IO.eprintln s!"error: target not found: {rawTarget}"
      return 2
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
      let parent := targetPath.parent.getD (FilePath.mk ".")
      let fname := targetPath.fileName.getD rawTarget
      pure (parent, #[fname])
  if entryFiles.isEmpty then
    IO.eprintln s!"error: no .sol files found under {targetPath}"
    return 2
  let explicitRoots ←
    match opts.functions.mapM parseFunctionSig with
    | .ok rs => pure rs
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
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
          targets := targets.push { dc with roots }
  if targets.isEmpty then
    IO.eprintln "error: no matching contracts with public/external functions found"
    return 2
  let env ← initImporterEnv verityRoot
  let totalStart ← IO.monoMsNow
  let mut results : Array ContractSurveyResult := #[]
  let mut allSupported := true
  for t in targets do
    let r ← runSingleSurvey env verityRoot projectRoot t.entry t.name t.roots opts
    if r.status != "supported" then allSupported := false
    results := results.push r
  let totalMs := (← IO.monoMsNow) - totalStart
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

unsafe def main (args : List String) : IO UInt32 := do
  Lean.enableInitializersExecution
  Compiler.ImportCheckMain.runCli args
