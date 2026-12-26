#!/usr/bin/env python3
"""Hermetic cas.lean.ci cache for the `SolidityImportSmoke` Lean build.

Building `SolidityImportSmoke` elaborates 366 modules (and compiles every
pinned `solc` fixture through the importer), ~18 minutes on a cold runner. The
build's inputs are exactly the importer sources, the smoke contracts, and the
`Verity`/`Compiler` Lean modules they import, so a SHA-256 digest over those
inputs names a reusable build: `restore` rehydrates
`.lake/build/lib/lean/Contracts/SolidityImportSmoke*` and
`.lake/build/ir/Contracts/SolidityImportSmoke*` from cas.lean.ci
(`turbo-lean cache artifact-pull`) and reports `cache-hit=true` through `$GITHUB_OUTPUT` so CI skips the rebuild, while `save`
packs those exact paths and pushes them (`--keep 5`) after a build.

The digest is deterministic: every input file is hashed in sorted relative-path
order (symlinks contribute their target, regular files their contents), and
`.olean`/build outputs never contribute.

Usage:
    python3 scripts/solidity_import_smoke_cache.py digest    # print the digest
    python3 scripts/solidity_import_smoke_cache.py restore   # pull + extract
    python3 scripts/solidity_import_smoke_cache.py save      # pack + push
"""
from __future__ import annotations

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
from pathlib import Path

# Digest inputs: everything the SolidityImportSmoke build can observe.
FIXED_INPUTS = (
    "lean-toolchain", "lake-manifest.json", "lakefile.lean", "scripts/setup_solc_import.py",
    "Verity/Core.lean",
)
TREE_INPUTS = ("Compiler/SolidityImport", "Contracts/SolidityImportSmoke")
LEAN_TREE_INPUTS = ("Verity/Core", "Compiler")
# Never hashed: Lake/turbo-lean outputs inside the input trees.
EXCLUDED_SUFFIXES = (".olean", ".o", ".ilean", ".trace", ".ibc")
EXCLUDED_PARTS = (".lake",)
# Archive members saved/restored around the smoke build.
CACHE_MEMBERS = (
    ".lake/build/lib/lean/Contracts/SolidityImportSmoke*",
    ".lake/build/ir/Contracts/SolidityImportSmoke*",
)
CACHE_KEY_PREFIX = "solidity-import-smoke"


class SmokeCacheError(RuntimeError):
    """A cache operation failed (digest miss, nothing to pack, ...)."""


def resolve_turbo_bin(explicit: str | None = None) -> str:
    """The `turbo-lean` binary: --turbo-bin, $TURBO_LEAN, or PATH."""
    candidate = explicit or os.environ.get("TURBO_LEAN") or ""
    if not candidate:
        candidate = shutil.which("turbo-lean") or ""
    return candidate


def supports(turbo_bin: str, subcommand: str) -> bool:
    """Whether the binary implements `cache artifact-<subcommand>`."""
    if not turbo_bin:
        return False
    probe = subprocess.run(
        [turbo_bin, "cache", f"artifact-{subcommand}", "--help"],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    return probe.returncode == 0


def _iter_input_files(root: Path) -> list[Path]:
    files: list[Path] = []
    for rel in FIXED_INPUTS:
        path = root / rel
        if path.is_file():
            files.append(path)
    for rel in TREE_INPUTS:
        base = root / rel
        if base.is_dir():
            files.extend(p for p in base.rglob("*") if p.is_file() or p.is_symlink())
    for rel in LEAN_TREE_INPUTS:
        base = root / rel
        if base.is_dir():
            files.extend(p for p in base.rglob("*.lean") if p.is_file() or p.is_symlink())
    return files


def _excluded(path: Path) -> bool:
    if path.suffix in EXCLUDED_SUFFIXES:
        return True
    return any(part in EXCLUDED_PARTS for part in path.parts)


def input_digest(root: Path) -> str:
    """Deterministic SHA-256 over the smoke build's input files."""
    digest = hashlib.sha256()
    seen: set[Path] = set()
    for path in sorted(_iter_input_files(root), key=lambda p: os.path.normpath(str(p))):
        rel = path.relative_to(root).as_posix()
        key = Path(os.path.normpath(str(path)))
        if key in seen or _excluded(key):
            continue
        seen.add(key)
        digest.update(rel.encode("utf-8"))
        digest.update(b"\0")
        if path.is_symlink():
            digest.update(b"L")
            digest.update(os.readlink(path).encode("utf-8"))
        else:
            digest.update(b"F")
            digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def cache_key(digest: str) -> str:
    return f"{CACHE_KEY_PREFIX}-{digest}"


def archive_path(root: Path, digest: str) -> Path:
    return root / ".lake" / f"{CACHE_KEY_PREFIX}-{digest}.tar.zst"


def _expand_members(root: Path) -> list[str]:
    """Cache member paths that exist, globbed from the fixed member patterns."""
    import glob as _glob

    members: list[str] = []
    for pattern in CACHE_MEMBERS:
        members.extend(sorted(_glob.glob(str(root / pattern))))
    return [os.path.relpath(m, root) for m in members]


def restore(root: Path, turbo_bin: str) -> int:
    if not supports(turbo_bin, "pull"):
        print("turbo-lean lacks `cache artifact-pull`; skipping SolidityImportSmoke restore")
        return 0
    digest = input_digest(root)
    key = cache_key(digest)
    archive = archive_path(root, digest)
    archive.parent.mkdir(parents=True, exist_ok=True)
    pull = subprocess.run(
        [turbo_bin, "cache", "artifact-pull", "--key", key, "--out", str(archive)],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    if pull.returncode != 0 or not archive.is_file():
        # A normal cache miss is not an error: the caller (CI) simply builds
        # the smoke targets, so exit 0 keeps GitHub Actions annotation-free.
        print(f"SolidityImportSmoke cache miss for {digest[:12]} ({key}); building it")
        return 0
    # The archive only ever contains the CACHE_MEMBERS paths (save packs those
    # exact paths), so extract everything it holds and verify the outputs.
    extract = subprocess.run(
        ["tar", "-I", "zstd", "-xf", str(archive), "-C", str(root)],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    archive.unlink(missing_ok=True)
    smoke_oleans = root / ".lake/build/lib/lean/Contracts"
    smoke_ir = root / ".lake/build/ir/Contracts"
    restored = (
        (list(smoke_oleans.glob("SolidityImportSmoke*")) if smoke_oleans.is_dir() else [])
        + (list(smoke_ir.glob("SolidityImportSmoke*")) if smoke_ir.is_dir() else [])
    )
    if extract.returncode != 0 or not restored:
        print("restored SolidityImportSmoke archive was empty; building it", file=sys.stderr)
        return 1
    print(f"restored SolidityImportSmoke build {key} from cas.lean.ci")
    github_output = os.environ.get("GITHUB_OUTPUT")
    if github_output:
        with open(github_output, "a", encoding="utf-8") as handle:
            handle.write("cache-hit=true\n")
    return 0


def save(root: Path, turbo_bin: str) -> int:
    if not supports(turbo_bin, "push"):
        print("turbo-lean lacks `cache artifact-push`; skipping SolidityImportSmoke save")
        return 0
    digest = input_digest(root)
    key = cache_key(digest)
    members = _expand_members(root)
    if not members:
        raise SmokeCacheError("no SolidityImportSmoke build outputs found under .lake/build")
    archive = archive_path(root, digest)
    archive.parent.mkdir(parents=True, exist_ok=True)
    try:
        pack = subprocess.run(
            ["tar", "-h", "-I", "zstd -T0 -3", "-cf", str(archive), "-C", str(root), *members],
        )
        if pack.returncode != 0:
            raise SmokeCacheError(f"packing {archive.name} failed (exit {pack.returncode})")
        push = subprocess.run(
            [turbo_bin, "cache", "artifact-push", "--key", key, str(archive), "--keep", "5"],
            stdout=subprocess.DEVNULL,
        )
        if push.returncode != 0:
            raise SmokeCacheError(f"pushing {key} to cas.lean.ci failed (exit {push.returncode})")
        print(f"saved SolidityImportSmoke build {key} to cas.lean.ci ({len(members)} paths)")
        return 0
    finally:
        # No stray .tar.zst in the worktree.
        archive.unlink(missing_ok=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("command", choices=("digest", "restore", "save"))
    parser.add_argument("--root", type=Path, default=Path("."), help="project root")
    parser.add_argument("--turbo-bin", default=None, help="turbo-lean binary (default: $TURBO_LEAN or PATH)")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    if args.command == "digest":
        print(input_digest(root))
        return 0
    try:
        if args.command == "restore":
            return restore(root, resolve_turbo_bin(args.turbo_bin))
        return save(root, resolve_turbo_bin(args.turbo_bin))
    except SmokeCacheError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
