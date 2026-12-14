import Lean
import Compiler.SolidityImport.HostSha256

/-!
# Importer sources hashed into `sourceDigest`

`sourceDigest` must identify the importer that produced a model. The hashed
files are computed, not listed by hand, so a new or moved module is covered
without an edit here:

* every module in the import closure of `Compiler.SolidityImport.Import` whose
  source file lies under the importer's source root. That closure includes the
  execution semantics the model is interpreted by (`Verity.Core.Model.Denote`
  and its imports) and `Compiler.CompilationModel`. Lean core, Std and other
  packages' modules have no file under the source root and are not hashed;
* every regular `.lean` file under `Compiler/SolidityImport/`, whether or not
  `Import` imports it, except test sources (`isImporterTestSource`) and hidden
  entries. The modules those files import are not hashed unless `Import` also
  imports them.

Each file is hashed with the host's SHA-256 tool, the one that already checks
the pinned solc binary (`sha256Files`, from a fixed list of absolute paths, never
`PATH`); the importer frames the relative paths and their digests as JSON.
-/

namespace Compiler.CompilationModel.SolidityImport

open Lean System

/-- The module whose import closure is hashed. -/
def importerRootModule : Name := `Compiler.SolidityImport.Import

/-- The importer's directory, relative to the source root. -/
def importerDirectory : String := "Compiler/SolidityImport"

/-- Test sources in the importer's directory are not digest inputs: a file
whose name ends in `Test.lean` or `Tests.lean`. -/
def isImporterTestSource (rel : String) : Bool :=
  rel.endsWith "Test.lean" || rel.endsWith "Tests.lean"

/-- `Compiler.SolidityImport.Import` ↦ `Compiler/SolidityImport/Import.lean`. -/
def moduleSourcePath (mod : Name) : String :=
  "/".intercalate (mod.components.map (·.toString (escape := false))) ++ ".lean"

/-- `root` and every module it imports, directly or transitively, read from the
module data of `env`. Sorted by name. -/
def importClosure (env : Environment) (root : Name) : Except String (Array Name) := do
  let mut seen : NameSet := {}
  let mut stack := #[root]
  while !stack.isEmpty do
    let mod := stack.back!
    stack := stack.pop
    unless seen.contains mod do
      seen := seen.insert mod
      let some idx := env.getModuleIdx? mod
        | throw s!"module {mod} is not imported by this file"
      let some data := env.header.moduleData[idx.toNat]?
        | throw s!"no module data for {mod}"
      for imp in data.imports do
        unless seen.contains imp.module do stack := stack.push imp.module
  return (seen.toArray.qsort Name.lt)

/-- Whether a directory entry is hidden (`.git`, an editor lock `.#Import.lean`). -/
private def isHiddenEntry (path : FilePath) : Bool :=
  (path.fileName.getD "").startsWith "."

/-- The regular `.lean` files under `sourceRoot/Compiler/SolidityImport/`,
relative to `sourceRoot`. Test sources, hidden entries and symbolic links are
skipped, and symlinked or hidden subdirectories are not entered: an editor's
dangling lock link must not make the hash tool fail. -/
def importerDirectorySources (sourceRoot : FilePath) : IO (Array String) := do
  let dir := sourceRoot / importerDirectory
  unless ← dir.isDir do throw (IO.userError s!"importer source missing: {dir}")
  let prefixLen := dir.toString.length + 1
  let enter (sub : FilePath) : IO Bool := do
    return !isHiddenEntry sub && (← sub.symlinkMetadata).type == .dir
  let mut out : Array String := #[]
  for path in ← dir.walkDir enter do
    if path.extension == some "lean" && !isHiddenEntry path &&
        (← path.symlinkMetadata).type == .file then
      let rel := importerDirectory ++ "/" ++ (path.toString.drop prefixLen).toString
      unless isImporterTestSource rel do out := out.push rel
  return out

/-- Every digest input relative to `sourceRoot`, sorted and without duplicates:
the import closure of `importerRootModule` in `env` restricted to files under
`sourceRoot`, and `importerDirectorySources`. -/
def importerDigestSources (env : Environment) (sourceRoot : FilePath) : IO (Array String) := do
  let closure ← match importClosure env importerRootModule with
    | .ok mods => pure mods
    | .error e => throw (IO.userError s!"importer digest: {e}")
  let mut rels : Array String := #[]
  for mod in closure do
    let rel := moduleSourcePath mod
    if ← (sourceRoot / rel).pathExists then rels := rels.push rel
  rels := rels ++ (← importerDirectorySources sourceRoot)
  let sorted := rels.qsort (· < ·)
  return sorted.foldl (init := #[]) fun acc r => if acc.back? == some r then acc else acc.push r

/-- The `importerSources` member of the digest input: each input's path
relative to the source root, mapped to the SHA-256 of its bytes. -/
def importerSourcesJson (env : Environment) (sourceRoot : FilePath) : IO Json := do
  let rels ← importerDigestSources env sourceRoot
  let hashes ← sha256Files (rels.map fun (rel : String) => sourceRoot / rel)
  return Json.mkObj ((rels.zip hashes).toList.map fun (rel, h) => (rel, Json.str h))

/-- Walk up from `startDir` to the nearest directory containing `lakefile.lean`
or `lakefile.toml`. Fails closed when no package root exists. -/
def findPackageRoot (startDir : FilePath) : IO (Except String FilePath) := do
  let mut pkg ←
    try IO.FS.realPath startDir
    catch _ => pure startDir
  while !(← (pkg / "lakefile.lean").pathExists) && !(← (pkg / "lakefile.toml").pathExists) do
    let some parent := pkg.parent | return .error "package root not found"
    if parent == pkg then return .error "package root not found"
    pkg := parent
  return .ok pkg

/-- Strip Lake's guillemet quoting (`«verity-core»` ↦ `verity-core`). -/
def unquoteLakePackageName (name : String) : String :=
  let s := name.trimAscii.toString
  if s.startsWith "«" && s.endsWith "»" then
    ((s.drop 1).dropEnd 1).toString
  else
    s

private def resolveRelativePath (base : FilePath) (p : FilePath) : FilePath :=
  if p.isAbsolute then p else base / p

private def hasImporterSource (dir : FilePath) : IO Bool :=
  (dir / "Compiler/SolidityImport/Import.lean").pathExists

/-- Resolve the Verity source root from a Lake package directory (either the
repo root itself or a `packages/<subpkg>` directory whose `srcDir` is `../..`). -/
def sourceRootFromPackageDir (pkgDir : FilePath) : IO (Option FilePath) := do
  if ← hasImporterSource pkgDir then
    return some (← IO.FS.realPath pkgDir)
  let parentRoot := pkgDir / ".." / ".."
  if ← hasImporterSource parentRoot then
    return some (← IO.FS.realPath parentRoot)
  return none

/-- Resolve the active Verity source root from the `.olean` path returned by
`Lean.findOLean` by walking up to the enclosing Lake package directory. -/
def sourceRootFromOleanPath (oleanPath : FilePath) : IO (Option FilePath) := do
  let some startDir := oleanPath.parent | return none
  match ← findPackageRoot startDir with
  | .ok pkgDir => sourceRootFromPackageDir pkgDir
  | .error _ => return none

/-- Resolve the active importer source root from `pkgRoot / "lake-manifest.json"`,
honoring `packagesDir`, git `subDir`, guillemet-quoted package names, and
relative/absolute `path` dependencies. Fails closed on malformed manifests or
when multiple distinct importer source trees are listed. -/
def sourceRootFromManifest (pkgRoot : FilePath) : IO (Except String (Option FilePath)) := do
  let manifestPath := pkgRoot / "lake-manifest.json"
  unless ← manifestPath.pathExists do
    return .ok none
  let raw ← IO.FS.readFile manifestPath
  let json ← match Json.parse raw with
    | .ok j => pure j
    | .error e => return .error s!"invalid lake-manifest.json at {manifestPath}: {e}"
  let packagesDir :=
    match json.getObjValAs? String "packagesDir" with
    | .ok d => if d.isEmpty then ".lake/packages" else d
    | .error _ => ".lake/packages"
  let pkgs ← match json.getObjVal? "packages" with
    | .ok (.arr items) => pure items
    | .ok _ => return .error s!"invalid lake-manifest.json at {manifestPath}: packages is not an array"
    | .error _ => return .ok none
  let mut found : Array FilePath := #[]
  for entry in pkgs do
    let pkgType := (entry.getObjValAs? String "type").toOption.getD ""
    let candidateDir? : Option FilePath :=
      if pkgType == "git" then
        match (entry.getObjValAs? String "name").toOption with
        | none => none
        | some rawName =>
          let pkgName := unquoteLakePackageName rawName
          let baseDir := resolveRelativePath pkgRoot (FilePath.mk packagesDir) / pkgName
          match (entry.getObjValAs? String "subDir").toOption with
          | some sub => if sub.isEmpty then some baseDir else some (baseDir / sub)
          | none => some baseDir
      else if pkgType == "path" then
        match (entry.getObjValAs? String "dir").toOption with
        | none => none
        | some dirStr => some (resolveRelativePath pkgRoot (FilePath.mk dirStr))
      else
        none
    if let some pkgDir := candidateDir? then
      if let some root ← sourceRootFromPackageDir pkgDir then
        unless found.contains root do
          found := found.push root
  if found.size > 1 then
    return .error s!"ambiguous importer source root in {manifestPath}: {found.toList}"
  return .ok found[0]?

/-- Resolve the active importer source root for `pkgRoot`, cross-checking
`lake-manifest.json` against the active `Import.olean` path when available.
Fails closed on missing, ambiguous, or mismatched source roots. -/
def resolveImporterSourceRoot
    (pkgRoot : FilePath) (activeOlean? : Option FilePath := none) : IO (Except String FilePath) := do
  let oleanRoot? ← match activeOlean? with
    | none => pure none
    | some oleanPath =>
      match ← sourceRootFromOleanPath oleanPath with
      | some root => pure (some root)
      | none =>
        return .error s!"importer source missing for active olean: {oleanPath}"
  if ← hasImporterSource pkgRoot then
    let root ← IO.FS.realPath pkgRoot
    if let some oRoot := oleanRoot? then
      if oRoot != root then
        return .error s!"importer source mismatch: package root is {root}, but active Import.olean is from {oRoot}"
    return .ok root
  let manifestRoot? ← match ← sourceRootFromManifest pkgRoot with
    | .ok r => pure r
    | .error e => return .error e
  match manifestRoot?, oleanRoot? with
  | some mRoot, some oRoot =>
    if mRoot == oRoot then
      return .ok mRoot
    else
      return .error s!"importer source mismatch: lake-manifest.json resolves to {mRoot}, but active Import.olean is from {oRoot}"
  | some mRoot, none => return .ok mRoot
  | none, some oRoot => return .ok oRoot
  | none, none =>
    return .error s!"importer source missing: could not resolve active Compiler/SolidityImport/Import.lean from {pkgRoot}"

end Compiler.CompilationModel.SolidityImport
