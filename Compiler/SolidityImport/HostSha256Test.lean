import Compiler.SolidityImport.HostSha256

/-!
The host SHA-256 tool's locations (`sha256ToolCandidates`), checked when this module
builds. The tool vouches for the pinned solc binary, so it is never looked up on
`PATH`: every candidate is an absolute path, and the list is fixed. The run-time
checks (digests, fallback order) are check 5 of `importer-digest-test`.
-/

namespace Compiler.CompilationModel.SolidityImport.HostSha256Test

open Compiler.CompilationModel.SolidityImport

-- Linux: `/usr/bin` first (unchanged where it exists), then `/bin`, NixOS and Guix System.
#guard (sha256ToolCandidates false).map (·.path) == #["/usr/bin/sha256sum", "/bin/sha256sum",
  "/run/current-system/sw/bin/sha256sum", "/run/current-system/profile/bin/sha256sum"]
#guard (sha256ToolCandidates false).all (·.args.isEmpty)

-- macOS: the system `shasum` only, selecting SHA-256.
#guard sha256ToolCandidates true == #[{ path := "/usr/bin/shasum", args := #["-a", "256"] }]

-- Never a name `PATH` could resolve: every candidate is absolute, on both platforms.
#guard ((sha256ToolCandidates false) ++ (sha256ToolCandidates true)).all
  (·.path.startsWith "/")

end Compiler.CompilationModel.SolidityImport.HostSha256Test
