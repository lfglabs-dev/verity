/-!
# The host SHA-256 tool

The importer hashes two things with the host's SHA-256 tool: the pinned solc
binary, before and after each run, against its pinned digests (`verifyCompiler`),
and its own source files for `sourceDigest` (`importerSourcesJson`).

The tool is a fixed, ordered list of absolute paths (`sha256ToolCandidates`), and
the first one that exists is used. `PATH`, environment variables and the working
directory are never consulted, so a `sha256sum` planted on `PATH` cannot vouch
for a wrong compiler. Every location is owned by the system's administrator, as
`/usr/bin` is (see `docs/TRUST_ASSUMPTIONS.md`).

SHA-256 is not computed in Lean here: the importer runs in the Lean interpreter
during elaboration, where the pure-Lean `Sha256Engine.sha256` takes about 12 s
per MB. Every import hashes a 11–17 MB compiler three times and about 2.5 MB of
importer sources.
-/

namespace Compiler.CompilationModel.SolidityImport

open System

/-- A SHA-256 tool: its absolute path and the arguments that select SHA-256. -/
structure Sha256Tool where
  path : String
  args : Array String := #[]
  deriving Repr, BEq

/-- Where the importer looks for the SHA-256 tool, in order. Linux: coreutils at
`/usr/bin` and `/bin` (separate directories without the merged `/usr`), then
the system profiles of NixOS and Guix System, which have no `/usr/bin/sha256sum`.
macOS: the system's `shasum`. Never a relative name, so never `PATH`. -/
def sha256ToolCandidates (isOSX : Bool := System.Platform.isOSX) : Array Sha256Tool :=
  if isOSX then #[{ path := "/usr/bin/shasum", args := #["-a", "256"] }]
  else #[{ path := "/usr/bin/sha256sum" }, { path := "/bin/sha256sum" },
    { path := "/run/current-system/sw/bin/sha256sum" },
    { path := "/run/current-system/profile/bin/sha256sum" }]

/-- The first candidate that is a regular file (after following symbolic links:
the NixOS and Guix profiles link into their read-only stores), or why there is
none. -/
def resolveSha256Tool (candidates : Array Sha256Tool := sha256ToolCandidates) :
    IO (Except String Sha256Tool) := do
  for tool in candidates do
    let isFile ← try pure ((← FilePath.metadata tool.path).type == .file) catch _ => pure false
    if isFile then return .ok tool
  let tried := ", ".intercalate (candidates.map (·.path)).toList
  return .error s!"no SHA-256 tool at any of its fixed locations ({tried}); \
    the importer does not look one up on PATH"

/-- Lowercase hex SHA-256 of each file, in order, from one run of `tool`. -/
def sha256FilesWith (tool : Sha256Tool) (paths : Array FilePath) : IO (Array String) := do
  if paths.isEmpty then return #[]
  let out ← try
      IO.Process.output { cmd := tool.path, args := tool.args ++ #["--"] ++ paths.map (·.toString) }
    catch e => throw (IO.userError s!"cannot run the SHA-256 tool {tool.path}: {e}")
  unless out.exitCode == 0 do
    throw (IO.userError
      s!"the SHA-256 tool {tool.path} failed (exit code {out.exitCode}): {out.stderr}")
  let lines := (out.stdout.splitOn "\n").filter (!·.isEmpty) |>.toArray
  unless lines.size == paths.size do
    throw (IO.userError
      s!"the SHA-256 tool {tool.path} printed {lines.size} digests for {paths.size} files")
  lines.mapM fun line => do
    -- A file name that needs escaping makes the tool prefix the line with `\`.
    let line := if line.startsWith "\\" then (line.drop 1).toString else line
    let hex := (line.take 64).toString
    unless hex.length == 64 && hex.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
      throw (IO.userError s!"the SHA-256 tool {tool.path}: unexpected output line {line}")
    pure hex

/-- Lowercase hex SHA-256 of each file, in order, from one run of the host's
SHA-256 tool (`resolveSha256Tool`). -/
def sha256Files (paths : Array FilePath) : IO (Array String) := do
  if paths.isEmpty then return #[]
  match ← resolveSha256Tool with
  | .ok tool => sha256FilesWith tool paths
  | .error e => throw (IO.userError e)

/-- Lowercase hex SHA-256 of one file, or why the host tool could not compute it. -/
def sha256File? (path : FilePath) : IO (Except String String) := do
  try
    match ← sha256Files #[path] with
    | #[h] => return .ok h
    | hs => return .error s!"expected one digest, got {hs.size}"
  catch e => return .error (toString e)

end Compiler.CompilationModel.SolidityImport
