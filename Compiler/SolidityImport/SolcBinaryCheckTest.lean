import Compiler.SolidityImport.Import

/-!
Messages of `solcBinaryProblem?`, the importer's check of its pinned solc binary.
A missing binary (a worktree whose `.lake` was copied without `solidity-import/`)
must say so and name the setup command, not report a checksum mismatch.
-/

namespace Compiler.CompilationModel.SolidityImport.SolcBinaryCheckTest

open Compiler.CompilationModel.SolidityImport

private def pinned : Array String := #["aa", "bb"]

-- Missing binary: "not installed", the path, and the setup command; never "checksum mismatch".
#guard (solcBinaryProblem? "solc-0.8.34" "/w/.lake/solidity-import/solc-0.8.34" false
    (.error "not installed") pinned).any
  fun m => (m.splitOn "is not installed at /w/.lake/solidity-import/solc-0.8.34").length > 1 &&
    (m.splitOn "scripts/setup_solc_import.py --all").length > 1 &&
    (m.splitOn "checksum mismatch").length == 1

-- Installed but not hashable: the message says so and carries the tool's error, and does
-- not send the user to the setup script (reinstalling solc cannot fix a missing tool).
#guard (solcBinaryProblem? "solc-0.8.34" "/p" true
    (.error "no SHA-256 tool at any of its fixed locations (/usr/bin/sha256sum)") pinned).any
  fun m => (m.splitOn "cannot compute the SHA-256 of /p: no SHA-256 tool").length > 1 &&
    (m.splitOn "/usr/bin/sha256sum").length > 1 &&
    (m.splitOn "setup_solc_import").length == 1 &&
    (m.splitOn "checksum mismatch").length == 1

-- Installed with a foreign digest: a real checksum mismatch, with the digest found.
#guard (solcBinaryProblem? "solc-0.8.34" "/p" true (.ok "cc") pinned).any
  fun m => (m.splitOn "compiler checksum mismatch: /p has SHA-256 cc").length > 1

-- Installed with a pinned digest: no problem.
#guard (solcBinaryProblem? "solc-0.8.34" "/p" true (.ok "bb") pinned).isNone

end Compiler.CompilationModel.SolidityImport.SolcBinaryCheckTest
