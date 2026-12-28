#!/usr/bin/env python3
"""Hydrate `.lake/packages` from `lake-manifest.json` without `lake update`.

Lake's dependency resolution (`lake update`, and the `lake exe cache get` +
`lake update` pair in `.github/actions/setup-lean/action.yml`) re-resolves every
dependency and runs Lake's own package graph before a single byte of a package
is on disk. On cold, zero-Lake runners this burns minutes of `lake` CPU on a
task that is a pure sequence of `git fetch --depth 1 <url> <rev>` calls.

This script reads the committed `lake-manifest.json` (`packages` array and
`packagesDir`, defaulting to `.lake/packages`) and materializes each git package
checkout directly:

- `<packagesDir>/<name>/.git` already at `<rev>`: skipped (idempotent).
- otherwise: `git init -q`, `git fetch --depth 1 <url> <rev>` (with 3 transient
  retries after 2s, 5s and 15s) and `git checkout -q FETCH_HEAD`.

The result is byte-identical to what Lake would check out (same pinned revs),
without invoking `lake` at all.

Usage:
    python3 scripts/materialize_lake_packages.py [--root DIR]
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

# Delays between `git fetch --depth 1` retries (3 transient retries).
FETCH_RETRY_DELAYS = (2, 5, 15)


class HydrationError(RuntimeError):
    """A package could not be materialized from its manifest entry."""


def load_manifest(root: Path) -> tuple[list[dict], Path]:
    """The git package entries of `lake-manifest.json` and the packages dir."""
    manifest_path = root / "lake-manifest.json"
    if not manifest_path.is_file():
        raise HydrationError(f"missing {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    packages_dir = manifest.get("packagesDir") or ".lake/packages"
    entries = [
        entry
        for entry in manifest.get("packages", [])
        if entry.get("type") == "git" and entry.get("name") and entry.get("url") and entry.get("rev")
    ]
    return entries, root / packages_dir


def checked_out_rev(pkg_dir: Path) -> str | None:
    """HEAD of an existing `.git` checkout, or None when absent/invalid."""
    if not (pkg_dir / ".git").exists():
        return None
    result = subprocess.run(
        ["git", "-C", str(pkg_dir), "rev-parse", "--verify", "-q", "HEAD"],
        capture_output=True,
        text=True,
    )
    if result.returncode != 0:
        return None
    return result.stdout.strip() or None


def fetch_with_retries(pkg_dir: Path, url: str, rev: str) -> None:
    """`git fetch --depth 1 <url> <rev>` with 3 transient retries (2s, 5s, 15s)."""
    attempts = 1 + len(FETCH_RETRY_DELAYS)
    for attempt in range(attempts):
        result = subprocess.run(
            ["git", "-C", str(pkg_dir), "fetch", "--depth", "1", url, rev],
            capture_output=True,
            text=True,
        )
        if result.returncode == 0:
            return
        if attempt < len(FETCH_RETRY_DELAYS):
            delay = FETCH_RETRY_DELAYS[attempt]
            print(
                f"::warning::git fetch of {url} at {rev[:12]} failed "
                f"(exit {result.returncode}); retrying in {delay}s",
                file=sys.stderr,
            )
            time.sleep(delay)
    stderr = (result.stderr or "").strip().splitlines()
    detail = stderr[-1] if stderr else f"exit {result.returncode}"
    raise HydrationError(f"could not fetch {url} at {rev}: {detail}")


def materialize_package(packages_dir: Path, entry: dict) -> bool:
    """Check out one manifest entry; True when it was already present."""
    name = entry["name"]
    url = entry["url"]
    rev = entry["rev"]
    pkg_dir = packages_dir / name
    if checked_out_rev(pkg_dir) == rev:
        return True
    pkg_dir.mkdir(parents=True, exist_ok=True)
    subprocess.run(["git", "init", "-q", str(pkg_dir)], check=True, capture_output=True)
    fetch_with_retries(pkg_dir, url, rev)
    subprocess.run(
        ["git", "-C", str(pkg_dir), "checkout", "-q", "FETCH_HEAD"],
        check=True,
        capture_output=True,
    )
    print(f"materialized {name} at {rev[:12]} from {url}")
    return False


def materialize_packages(root: Path) -> int:
    entries, packages_dir = load_manifest(root)
    skipped = 0
    fetched = 0
    for entry in entries:
        if materialize_package(packages_dir, entry):
            skipped += 1
        else:
            fetched += 1
    print(f"lake packages: {len(entries)} git entries ({skipped} already at their rev, {fetched} materialized)")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path("."), help="project root holding lake-manifest.json")
    args = parser.parse_args(argv)
    try:
        return materialize_packages(args.root)
    except (HydrationError, subprocess.CalledProcessError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
