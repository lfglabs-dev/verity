import Compiler.SolidityImport.SourceDigest
import Compiler.Sha256.Engine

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
5. The host SHA-256 tool (`HostSha256.lean`) prints the FIPS 180-4 digests, agrees
   with the independent `Sha256Engine` on inputs around the padding boundaries and
   on a multi-megabyte input, and is resolved from its fixed absolute locations in
   order, with a located error when none exists.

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
delegates source-root resolution to `resolveImporterSourceRoot`, and package-root
discovery to `findPackageRoot`. -/
def checkImportFramesSources : IO Unit := do
  let text ← IO.FS.readFile ((← IO.currentDir) / "Compiler/SolidityImport/Import.lean")
  let has (needle : String) := (text.splitOn needle).length > 1
  unless has "let importerSources ← importerSourcesJson (← getEnv) sourceRoot" &&
      has "(\"importerSources\", importerSources)" do
    fail s!"Import.lean no longer frames importerSourcesJson as importerSources"
  unless has "resolveImporterSourceRoot pkgRoot activeOlean?" do
    fail s!"Import.lean no longer delegates importerSourceRoot to resolveImporterSourceRoot"
  unless has "findPackageRoot startDir" do
    fail s!"Import.lean no longer delegates packageRoot to findPackageRoot"
  if has "moduleText sourceRoot" then
    fail s!"Import.lean reads importer sources by hand again (moduleText)"

/-- Lowercase hex of a digest. -/
private def hexOf (b : ByteArray) : String :=
  b.foldl (init := "") fun acc x =>
    let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    (acc.push (d (x.toNat / 16))).push (d (x.toNat % 16))

/-- 5. The host SHA-256 tool: FIPS 180-4 vectors, agreement with `Sha256Engine`, and
the fixed-location resolution. -/
def checkHostSha256 : IO Unit := do
  IO.FS.withTempDir fun tmp => do
    let rep (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)
    -- FIPS 180-4 / NIST CSRC example messages and their SHA-256 digests.
    let vectors : List (String × String) := [
      ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
      ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
      ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
      ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopq" ++
        "klmnopqrlmnopqrsmnopqrstnopqrstu",
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"),
      (rep 1000000 'a', "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")]
    let mut paths : Array System.FilePath := #[]
    let mut expected : Array String := #[]
    let mut i := 0
    for (msg, digest) in vectors do
      let p := tmp / s!"v{i}"
      IO.FS.writeFile p msg
      paths := paths.push p; expected := expected.push digest; i := i + 1
    -- Lengths around the 55/56 (one vs two padding blocks) and 64-byte boundaries, and
    -- a multi-megabyte input: the host tool against the pure-Lean engine.
    for n in [1, 55, 56, 63, 64, 65, 119, 120, 3 * 1024 * 1024 + 7] do
      let bytes := ByteArray.mk ((Array.range n).map fun k => UInt8.ofNat (k * 31 + 7))
      let p := tmp / s!"len{n}"
      IO.FS.writeBinFile p bytes
      paths := paths.push p; expected := expected.push (hexOf (Sha256Engine.sha256 bytes))
    let got ← sha256Files paths
    unless got == expected do
      fail s!"host SHA-256 disagrees with the reference digests: {got} vs {expected}"
    -- Resolution: the first existing candidate wins, missing ones are skipped, and no
    -- candidate yields an error naming every location tried.
    let tool ← match ← resolveSha256Tool with
      | .ok t => pure t
      | .error e => fail e
    let missing : Sha256Tool := { path := (tmp / "absent" / "sha256sum").toString }
    match ← resolveSha256Tool #[missing, tool, missing] with
    | .ok t => unless t == tool do fail s!"resolution skipped a present tool: {repr t}"
    | .error e => fail s!"resolution ignored a present tool: {e}"
    match ← resolveSha256Tool #[missing, { path := tmp.toString }] with
    | .ok t => fail s!"a missing tool or a directory resolved: {repr t}"
    | .error e =>
      unless (e.splitOn missing.path).length > 1 && (e.splitOn "PATH").length > 1 do
        fail s!"unexpected resolution error: {e}"
    -- A failing tool is reported with its path, not as a digest.
    let bad : Sha256Tool := { path := tool.path, args := tool.args ++ #["--no-such-option"] }
    match ← (sha256FilesWith bad #[paths[0]!]).toBaseIO with
    | .ok hs => fail s!"a failing tool produced digests {hs}"
    | .error e =>
      unless ((toString e).splitOn s!"the SHA-256 tool {tool.path} failed").length > 1 do
        fail s!"unexpected tool failure message: {e}"

private def writeFakeVerityTree (dir : System.FilePath) (importContent : String) : IO Unit := do
  IO.FS.createDirAll (dir / "Compiler" / "SolidityImport")
  IO.FS.createDirAll (dir / "packages" / "verity-core")
  IO.FS.writeFile (dir / "lakefile.lean") "package «verity»\n"
  IO.FS.writeFile (dir / "packages" / "verity-core" / "lakefile.lean") "package «verity-core»\n"
  IO.FS.writeFile (dir / "Compiler" / "SolidityImport" / "Import.lean") importContent

private def writeFakeOlean (pkgDir : System.FilePath) : IO System.FilePath := do
  let p := pkgDir / ".lake" / "build" / "lib" / "lean" / "Compiler" / "SolidityImport" / "Import.olean"
  IO.FS.createDirAll (p.parent.getD ".")
  IO.FS.writeFile p "fake-olean"
  return p

/-- 6. Active importer source-root and package-root resolution across Lake layouts:
`lakefile.lean` / `lakefile.toml`, migration with stale `.lake/packages/verity`,
relative/absolute `path` deps, custom `packagesDir`, ambiguity, shadowing `.olean`,
and missing active sources. -/
def checkSourceRootResolution (env : Environment) : IO Unit := do
  unless unquoteLakePackageName "«verity-core»" == "verity-core" &&
      unquoteLakePackageName "verity" == "verity" do
    fail "unquoteLakePackageName failed"
  IO.FS.withTempDir fun tmp => do
    -- (a) `findPackageRoot` supports both `lakefile.lean` and `lakefile.toml`
    for (name, lf) in [("lean-proj", "lakefile.lean"), ("toml-proj", "lakefile.toml")] do
      let proj := tmp / name
      let nested := proj / "src" / "sub"
      IO.FS.createDirAll nested
      IO.FS.writeFile (proj / lf) ""
      match ← findPackageRoot nested with
      | .ok got =>
        let exp ← IO.FS.realPath proj
        unless got == exp do fail s!"findPackageRoot ({lf}): got {got}, expected {exp}"
      | .error e => fail s!"findPackageRoot ({lf}) failed: {e}"

    -- (b) Repo root + shadowing `.olean` rejection
    let repoA := tmp / "repoA"
    let repoB := tmp / "repoB"
    writeFakeVerityTree repoA "-- repoA"
    writeFakeVerityTree repoB "-- repoB"
    let oleanA ← writeFakeOlean repoA
    let oleanB ← writeFakeOlean repoB
    match ← resolveImporterSourceRoot repoA (some oleanA) with
    | .ok got =>
      unless got == (← IO.FS.realPath repoA) do fail s!"repo root mismatch: {got}"
    | .error e => fail s!"repo root failed: {e}"
    match ← resolveImporterSourceRoot repoA (some oleanB) with
    | .ok got => fail s!"shadowing olean should have failed closed, got {got}"
    | .error _ => pure ()

    -- (c) Migration: stale `.lake/packages/verity` vs active `.lake/packages/verity-core`
    let mig := tmp / "mig-consumer"
    IO.FS.createDirAll mig
    IO.FS.writeFile (mig / "lakefile.toml") "name = \"mig\"\n"
    let staleDir := mig / ".lake" / "packages" / "verity"
    let activeDir := mig / ".lake" / "packages" / "verity-core"
    writeFakeVerityTree staleDir "-- stale-v1"
    writeFakeVerityTree activeDir "-- active-v1"
    let activeOlean ← writeFakeOlean (activeDir / "packages" / "verity-core")
    let staleOlean ← writeFakeOlean staleDir
    IO.FS.writeFile (mig / "lake-manifest.json")
      "{\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"git\",\"name\":\"«verity-core»\",\"subDir\":\"packages/verity-core\"}]}"
    let activeReal ← IO.FS.realPath activeDir
    let resolved ← match ← resolveImporterSourceRoot mig (some activeOlean) with
      | .ok r => pure r
      | .error e => fail s!"migration resolve failed: {e}"
    unless resolved == activeReal do
      fail s!"migration resolved to {resolved}, expected active {activeReal}"
    let before ← importerSourcesJson env resolved
    -- Editing stale checkout must NOT affect digest
    IO.FS.writeFile (staleDir / "Compiler" / "SolidityImport" / "Import.lean") "-- stale-v2"
    let afterStale ← importerSourcesJson env resolved
    unless before == afterStale do
      fail "editing stale .lake/packages/verity changed active digest"
    -- Editing active checkout MUST affect digest
    IO.FS.writeFile (activeDir / "Compiler" / "SolidityImport" / "Import.lean") "-- active-v2"
    let afterActive ← importerSourcesJson env resolved
    unless before != afterActive do
      fail "editing active .lake/packages/verity-core did not change digest"
    -- Shadowing olean from stale checkout must fail closed
    match ← resolveImporterSourceRoot mig (some staleOlean) with
    | .ok got => fail s!"stale olean mismatch should have failed closed, got {got}"
    | .error _ => pure ()

    -- (d) Relative and absolute `path` dependencies
    for (tag, dirVal) in [("rel", "../repoA/packages/verity-core"),
                          ("abs", ((← IO.FS.realPath repoA) / "packages" / "verity-core").toString)] do
      let pProj := tmp / s!"path-{tag}"
      IO.FS.createDirAll pProj
      IO.FS.writeFile (pProj / "lakefile.toml") s!"name = \"path-{tag}\"\n"
      IO.FS.writeFile (pProj / "lake-manifest.json")
        (Json.mkObj [("packages", Json.arr #[
          Json.mkObj [("type", Json.str "path"), ("name", Json.str "«verity-core»"), ("dir", Json.str dirVal)]
        ])]).compress
      match ← resolveImporterSourceRoot pProj none with
      | .ok got =>
        unless got == (← IO.FS.realPath repoA) do
          fail s!"path-{tag} resolved to {got}, expected {repoA}"
      | .error e => fail s!"path-{tag} failed: {e}"

    -- (e) Custom `packagesDir`
    let customProj := tmp / "custom-deps"
    IO.FS.createDirAll customProj
    IO.FS.writeFile (customProj / "lakefile.toml") "name = \"custom\"\n"
    let customPkg := customProj / "deps" / "verity-core"
    writeFakeVerityTree customPkg "-- custom"
    IO.FS.writeFile (customProj / "lake-manifest.json")
      "{\"packagesDir\":\"deps\",\"packages\":[{\"type\":\"git\",\"name\":\"verity-core\",\"subDir\":\"packages/verity-core\"}]}"
    match ← resolveImporterSourceRoot customProj none with
    | .ok got =>
      unless got == (← IO.FS.realPath customPkg) do fail s!"custom packagesDir resolved to {got}"
    | .error e => fail s!"custom packagesDir failed: {e}"

    -- (f) Ambiguous manifest (both `verity` and `verity-core` listed) fails closed
    let ambProj := tmp / "ambiguous"
    IO.FS.createDirAll ambProj
    IO.FS.writeFile (ambProj / "lakefile.toml") "name = \"amb\"\n"
    writeFakeVerityTree (ambProj / ".lake" / "packages" / "verity") "-- v"
    writeFakeVerityTree (ambProj / ".lake" / "packages" / "verity-core") "-- vc"
    IO.FS.writeFile (ambProj / "lake-manifest.json")
      "{\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"git\",\"name\":\"verity\"},{\"type\":\"git\",\"name\":\"«verity-core»\",\"subDir\":\"packages/verity-core\"}]}"
    match ← resolveImporterSourceRoot ambProj none with
    | .ok got => fail s!"ambiguous manifest should have failed closed, got {got}"
    | .error _ => pure ()

    -- (g) Missing active source fails closed
    let missProj := tmp / "missing"
    IO.FS.createDirAll missProj
    IO.FS.writeFile (missProj / "lakefile.toml") "name = \"miss\"\n"
    IO.FS.writeFile (missProj / "lake-manifest.json")
      "{\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"git\",\"name\":\"«verity-core»\",\"subDir\":\"packages/verity-core\"}]}"
    match ← resolveImporterSourceRoot missProj none with
    | .ok got => fail s!"missing source should have failed closed, got {got}"
    | .error _ => pure ()

/-- Runs the six checks, each on its own as the former per-check commands did, on
the environment of a file importing `importerRootModule` (its module data: the
import closure). Prints each failure; returns whether all held. -/
def runChecks : IO Bool := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := importerRootModule }] {}
  let mut ok := true
  for (name, check) in [("1 (import closure)", checkImportClosure env),
      ("2 (importer directory)", checkImporterDirectory env),
      ("3 (one edit, one entry)", checkEditChangesOneEntry env),
      ("4 (Import.lean frames the input)", checkImportFramesSources),
      ("5 (host SHA-256 tool)", checkHostSha256),
      ("6 (active source-root resolution)", checkSourceRootResolution env)] do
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
