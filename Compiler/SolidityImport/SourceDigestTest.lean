import Compiler.SolidityImport.SourceDigest

/-!
Coverage of `sourceDigest`'s importer inputs (#2829), run as the executable
`importer-digest-test` from the repository root on the environment of
`Compiler.SolidityImport.Import` loaded from its built `.olean`: `make lean-checks`
and CI run it (`lake exe importer-digest-test`) after building that module.

1. Every module the importer imports, directly or transitively, with a source
   file in this checkout is a digest input. The closure is recomputed here from
   the `import` lines of the source files, independently of the module data
   `importerDigestSources` reads.
2. Every non-test `.lean` file in `Compiler/SolidityImport/` is a digest input;
   test files are not.
3. In a scratch source root, editing one importer file changes its entry in the
   digest input and leaves the others unchanged; hidden entries are skipped.
4. `Import.lean` puts that input into the digest.

The checks assert membership and differences only, never a full list or a
digest of this checkout, so they do not change when a module is added. Each
failing check prints its error, and the executable then exits with code 1.
-/

namespace Compiler.CompilationModel.SolidityImport.SourceDigestTest

open Lean Compiler.CompilationModel.SolidityImport

/-- A failed check. -/
private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

/-- Module names on the `import` lines of a Lean source. Tokens that are not
module names (prose that happens to start with `import `) resolve to no file
and are dropped by the caller. -/
private def importedNames (text : String) : Array Name :=
  (text.splitOn "\n").foldl (init := #[]) fun acc line =>
    if line.startsWith "import " then
      ((line.drop 7).toString.splitOn " ").foldl (init := acc) fun acc tok =>
        if tok.isEmpty then acc else acc.push tok.toName
    else acc

/-- 1. The importer's import closure, from the source text. -/
def checkImportClosure (env : Environment) : IO Unit := do
  let root ← IO.currentDir
  let inputs ← importerDigestSources env root
  let mut seen : NameSet := {}
  let mut stack := #[importerRootModule]
  let mut localCount : Nat := 0
  while !stack.isEmpty do
    let mod := stack.back!
    stack := stack.pop
    if seen.contains mod then continue
    seen := seen.insert mod
    let rel := moduleSourcePath mod
    if ← (root / rel).pathExists then
      localCount := localCount + 1
      unless inputs.contains rel do
        fail s!"{rel} is in the importer's import closure but not a sourceDigest input"
      for imp in importedNames (← IO.FS.readFile (root / rel)) do
        stack := stack.push imp
  -- The closure reaches the model semantics and the compilation model.
  unless localCount ≥ 20 do
    fail s!"import closure suspiciously small: {localCount} local modules"
  for rel in ["Compiler/SolidityImport/Import.lean", "Verity/Core/Model/Denote.lean",
      "Compiler/CompilationModel.lean"] do
    unless inputs.contains rel do fail s!"{rel} is not a sourceDigest input"

/-- 2. Every non-test file of the importer directory, read with `readDir`. -/
def checkImporterDirectory (env : Environment) : IO Unit := do
  let root ← IO.currentDir
  let inputs ← importerDigestSources env root
  let mut files : Nat := 0
  for entry in ← (root / importerDirectory).readDir do
    if entry.fileName.endsWith ".lean" then
      let rel := importerDirectory ++ "/" ++ entry.fileName
      if isImporterTestSource rel then
        if inputs.contains rel then fail s!"test source {rel} is a sourceDigest input"
      else
        files := files + 1
        unless inputs.contains rel do fail s!"{rel} is not a sourceDigest input"
  unless files ≥ 20 do fail s!"importer directory suspiciously small: {files} files"
  unless !inputs.contains "Compiler/SolidityImport/SourceDigestTest.lean" do
    fail s!"this test file must not be a sourceDigest input"

/-- 3. Editing one file changes its entry and only its entry. -/
def checkEditChangesOneEntry (env : Environment) : IO Unit := do
  IO.FS.withTempDir fun tmp => do
    let dir := tmp / importerDirectory
    IO.FS.createDirAll (dir / "Nested")
    IO.FS.writeFile (dir / "A.lean") "abc"
    IO.FS.writeFile (dir / "Nested" / "B.lean") "def"
    IO.FS.writeFile (dir / "ATest.lean") "test"
    IO.FS.writeFile (dir / "README.md") "notes"
    IO.FS.writeFile (dir / ".#A.lean") "editor lock"
    let rels := (← importerDirectorySources tmp).qsort (· < ·)
    unless rels == #["Compiler/SolidityImport/A.lean", "Compiler/SolidityImport/Nested/B.lean"] do
      fail s!"unexpected directory sources {rels}"
    let hashes ← sha256Files (rels.map fun (rel : String) => tmp / rel)
    -- FIPS 180-2 test vector: SHA-256("abc").
    unless hashes[0]? == some "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" do
      fail s!"unexpected SHA-256 of \"abc\": {hashes}"
    -- The real environment's closure has no file under `tmp`, so only the
    -- directory files are inputs here.
    let before ← importerSourcesJson env tmp
    IO.FS.writeFile (dir / "Nested" / "B.lean") "deg"
    let after ← importerSourcesJson env tmp
    let entry (j : Json) (k : String) := (j.getObjValAs? String k).toOption
    let a := "Compiler/SolidityImport/A.lean"
    unless entry before a == entry after a && (entry before a).isSome do
      fail s!"an unedited file's entry changed: {before.compress} / {after.compress}"
    unless entry before "Compiler/SolidityImport/Nested/B.lean" !=
        entry after "Compiler/SolidityImport/Nested/B.lean" do
      fail s!"editing a file left the digest input unchanged: {after.compress}"

/-- 4. `importSlice` frames `importerSourcesJson` as the digest's `importerSources`,
not a hand-written file list. Read from the source because `importSlice` is
private and needs solc. -/
def checkImportFramesSources : IO Unit := do
  let text ← IO.FS.readFile ((← IO.currentDir) / "Compiler/SolidityImport/Import.lean")
  let has (needle : String) := (text.splitOn needle).length > 1
  unless has "let importerSources ← importerSourcesJson (← getEnv) sourceRoot" &&
      has "(\"importerSources\", importerSources)" do
    fail s!"Import.lean no longer frames importerSourcesJson as importerSources"
  if has "moduleText sourceRoot" then
    fail s!"Import.lean reads importer sources by hand again (moduleText)"

/-- Runs the four checks, each on its own as the former per-check commands did, on
the environment of a file importing `importerRootModule` (its module data: the
import closure). Prints each failure; returns whether all held. -/
def runChecks : IO Bool := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := importerRootModule }] {}
  let mut ok := true
  for (name, check) in [("1 (import closure)", checkImportClosure env),
      ("2 (importer directory)", checkImporterDirectory env),
      ("3 (one edit, one entry)", checkEditChangesOneEntry env),
      ("4 (Import.lean frames the input)", checkImportFramesSources)] do
    try check catch e =>
      IO.eprintln s!"importer-digest-test: check {name}: {e}"
      ok := false
  return ok

end Compiler.CompilationModel.SolidityImport.SourceDigestTest

/-- Silent and exit 0 when every check holds; otherwise each failure and exit 1. -/
def main : IO UInt32 := do
  try
    return if ← Compiler.CompilationModel.SolidityImport.SourceDigestTest.runChecks then 0 else 1
  catch e =>
    IO.eprintln s!"importer-digest-test: {e}"
    return 1
