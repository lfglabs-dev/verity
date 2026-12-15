#!/usr/bin/env python3
"""Verify the Mathlib/EvmYul-free `packages/verity-core` package surface (#3131).

Ensures downstream consumers importing `Verity.Core`, `Verity.Macro`,
`Compiler.CompilationModel`, or `Compiler.SolidityImport.Import` via
`packages/verity-core` do not pull in `evmyul`, `mathlib`, or any other
external Lake dependency, that every declared glob and its transitive import
closure is dependency-free and locally closed, and that root `verity` retains
its full proof dependencies.
"""

from __future__ import annotations

import json
import re
import sys
from collections import deque
from pathlib import Path

from property_utils import ROOT, extract_lean_header_imports_with_lines, scrub_lean_code, strip_lean_comments

BUILTIN_TOP_NAMESPACES = frozenset({"Init", "Std", "Lean", "Lake"})
REQUIRED_CORE_ROOTS = (
    "Verity.Core",
    "Verity.Macro",
    "Compiler.CompilationModel",
    "Compiler.SolidityImport.Import",
)
REQUIRED_DEFAULT_LIBS = ("Verity", "Compiler")

_REQUIRE_RE = re.compile(r"^\s*require\b", re.M)
_DEFAULT_LIB_RE = re.compile(r"@\[default_target\]\s*lean_lib\s+«([^»]+)»", re.S)
_ONE_GLOB_RE = re.compile(r"\.one\s+`([A-Za-z0-9_.']+)")
_AND_SUBMODULES_GLOB_RE = re.compile(r"\.andSubmodules\s+`([A-Za-z0-9_.']+)")
_SUBMODULES_GLOB_RE = re.compile(r"\.submodules\s+`([A-Za-z0-9_.']+)")


def _module_to_file(root: Path, module_name: str) -> Path:
    return root / Path(*module_name.split(".")).with_suffix(".lean")


def expand_lake_globs(lakefile: Path, source_root: Path) -> tuple[list[str], list[str]]:
    """Expand `.one`, `.submodules`, and `.andSubmodules` globs into module names."""
    contents = scrub_lean_code(lakefile.read_text(encoding="utf-8"))
    failures: list[str] = []
    modules: set[str] = set()

    for mod in _ONE_GLOB_RE.findall(contents):
        if _module_to_file(source_root, mod).is_file():
            modules.add(mod)
        else:
            failures.append(f"{lakefile}: missing module in .one glob: {mod}")

    for mod in _AND_SUBMODULES_GLOB_RE.findall(contents):
        root_file = _module_to_file(source_root, mod)
        if root_file.is_file():
            modules.add(mod)
        sub_dir = source_root / Path(*mod.split("."))
        if not sub_dir.is_dir():
            failures.append(f"{lakefile}: missing directory in .andSubmodules glob: {mod}")
            continue
        for p in sorted(sub_dir.rglob("*.lean")):
            modules.add(".".join(p.relative_to(source_root).with_suffix("").parts))

    for mod in _SUBMODULES_GLOB_RE.findall(contents):
        sub_dir = source_root / Path(*mod.split("."))
        if not sub_dir.is_dir():
            failures.append(f"{lakefile}: missing directory in .submodules glob: {mod}")
            continue
        sub_files = sorted(sub_dir.rglob("*.lean"))
        if not sub_files:
            failures.append(f"{lakefile}: empty directory in .submodules glob: {mod}")
            continue
        for p in sub_files:
            modules.add(".".join(p.relative_to(source_root).with_suffix("").parts))

    return failures, sorted(modules)


def find_external_import_chains(
    root: Path, entry_modules: list[str]
) -> list[tuple[str, list[str]]]:
    """Return `(external_import, chain)` for any non-builtin external import reachable from `entry_modules`."""
    visited: set[str] = set()
    queue: deque[tuple[str, list[str]]] = deque((m, [m]) for m in entry_modules)
    violations: list[tuple[str, list[str]]] = []

    while queue:
        mod, chain = queue.popleft()
        if mod in visited:
            continue
        visited.add(mod)
        path = _module_to_file(root, mod)
        if not path.is_file():
            top = mod.split(".")[0]
            if top not in BUILTIN_TOP_NAMESPACES:
                violations.append((mod, chain))
            continue
        imports = extract_lean_header_imports_with_lines(path.read_text(encoding="utf-8"))
        for imp, _line_no in imports:
            if imp in visited:
                continue
            imp_path = _module_to_file(root, imp)
            if imp_path.is_file():
                queue.append((imp, [*chain, imp]))
            else:
                top = imp.split(".")[0]
                if top not in BUILTIN_TOP_NAMESPACES:
                    violations.append((imp, [*chain, imp]))

    return violations


def find_uncovered_local_imports(root: Path, glob_modules: list[str]) -> list[tuple[str, str]]:
    """Return `(importer, imported)` pairs where a local repo module in the transitive closure is missing from `glob_modules`."""
    declared = set(glob_modules)
    visited: set[str] = set()
    queue: deque[str] = deque(glob_modules)
    missing: list[tuple[str, str]] = []

    while queue:
        mod = queue.popleft()
        if mod in visited:
            continue
        visited.add(mod)
        path = _module_to_file(root, mod)
        if not path.is_file():
            continue
        for imp, _line_no in extract_lean_header_imports_with_lines(path.read_text(encoding="utf-8")):
            if _module_to_file(root, imp).is_file():
                if imp not in declared:
                    missing.append((mod, imp))
                if imp not in visited:
                    queue.append(imp)

    return missing


def collect_verity_core_failures(root: Path = ROOT) -> list[str]:
    failures: list[str] = []
    pkg_dir = root / "packages" / "verity-core"
    lakefile = pkg_dir / "lakefile.lean"
    manifest = pkg_dir / "lake-manifest.json"
    toolchain = pkg_dir / "lean-toolchain"
    root_toolchain = root / "lean-toolchain"
    root_manifest = root / "lake-manifest.json"

    for required_file in (lakefile, manifest, toolchain):
        if not required_file.is_file():
            failures.append(f"missing required file: {required_file.relative_to(root)}")
    if failures:
        return failures

    # 1. Toolchain parity with root
    root_tc = root_toolchain.read_text(encoding="utf-8").strip()
    core_tc = toolchain.read_text(encoding="utf-8").strip()
    if core_tc != root_tc:
        failures.append(
            f"packages/verity-core/lean-toolchain ({core_tc!r}) != root lean-toolchain ({root_tc!r})"
        )

    # 2. Zero external Lake dependencies + meaningful default targets + `-O0` on Compiler
    raw_lakefile = lakefile.read_text(encoding="utf-8")
    stripped_lakefile = strip_lean_comments(raw_lakefile)
    lakefile_text = scrub_lean_code(raw_lakefile)
    if _REQUIRE_RE.search(lakefile_text):
        failures.append("packages/verity-core/lakefile.lean must not contain `require` directives")
    if 'moreLeancArgs := #["-O0"]' not in stripped_lakefile:
        failures.append(
            "packages/verity-core/lakefile.lean must preserve `moreLeancArgs := #[\"-O0\"]` on Compiler"
        )
    default_libs = set(_DEFAULT_LIB_RE.findall(stripped_lakefile))
    for req_lib in REQUIRED_DEFAULT_LIBS:
        if req_lib not in default_libs:
            failures.append(
                f"packages/verity-core/lakefile.lean must mark `lean_lib «{req_lib}»` as @[default_target]"
            )

    manifest_data = json.loads(manifest.read_text(encoding="utf-8"))
    if manifest_data.get("packages") != []:
        failures.append(
            f"packages/verity-core/lake-manifest.json must have empty packages list, got {manifest_data.get('packages')!r}"
        )

    # 3. Glob expansion covers required entrypoints
    glob_failures, glob_modules = expand_lake_globs(lakefile, root)
    failures.extend(glob_failures)
    for req_mod in REQUIRED_CORE_ROOTS:
        if req_mod not in glob_modules:
            failures.append(
                f"packages/verity-core/lakefile.lean must expose required entrypoint `{req_mod}`"
            )

    # 4. ALL declared globs and their full transitive closure must have zero external imports
    ext_violations = find_external_import_chains(root, glob_modules)
    for ext_mod, chain in ext_violations:
        failures.append(
            f"packages/verity-core declared glob transitively imports external module `{ext_mod}` via {' -> '.join(chain)}"
        )

    # 5. Declared globs must be locally closed (no missing local .olean dependency)
    for importer, imported in find_uncovered_local_imports(root, glob_modules):
        failures.append(
            f"packages/verity-core module `{importer}` imports local module `{imported}` which is not covered by its declared globs"
        )

    # 6. Import.lean delegates source-root and package-root resolution to SourceDigest,
    #    and SourceDigestTest exercises active source-root resolution behaviorally.
    import_lean = root / "Compiler" / "SolidityImport" / "Import.lean"
    source_digest = root / "Compiler" / "SolidityImport" / "SourceDigest.lean"
    source_digest_test = root / "Compiler" / "SolidityImport" / "SourceDigestTest.lean"
    if import_lean.is_file() and source_digest.is_file() and source_digest_test.is_file():
        import_text = strip_lean_comments(import_lean.read_text(encoding="utf-8"))
        digest_text = strip_lean_comments(source_digest.read_text(encoding="utf-8"))
        test_text = strip_lean_comments(source_digest_test.read_text(encoding="utf-8"))
        if "resolveImporterSourceRoot" not in import_text or "def resolveImporterSourceRoot" not in digest_text:
            failures.append(
                "Compiler/SolidityImport/Import.lean must delegate importerSourceRoot to SourceDigest.resolveImporterSourceRoot"
            )
        if "findPackageRoot" not in import_text or "def findPackageRoot" not in digest_text:
            failures.append(
                "Compiler/SolidityImport/Import.lean must delegate packageRoot to SourceDigest.findPackageRoot"
            )
        if "checkSourceRootResolution" not in test_text:
            failures.append(
                "Compiler/SolidityImport/SourceDigestTest.lean must run checkSourceRootResolution behavioral tests"
            )

    # 7. Root package still retains full proof dependencies (`evmyul`, `mathlib`)
    root_pkgs = {
        p.get("name")
        for p in json.loads(root_manifest.read_text(encoding="utf-8")).get("packages", [])
        if isinstance(p, dict)
    }
    for proof_dep in ("evmyul", "mathlib"):
        if proof_dep not in root_pkgs:
            failures.append(f"root lake-manifest.json must retain `{proof_dep}` for full proof targets")

    return failures


def main() -> int:
    failures = collect_verity_core_failures()
    if failures:
        print("verity-core package check failed:", file=sys.stderr)
        for failure in failures:
            print(f"  {failure}", file=sys.stderr)
        return 1
    print("verity-core package check passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
