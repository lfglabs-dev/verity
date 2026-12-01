#!/usr/bin/env python3
"""Assemble a Lake v4.31.0 CacheMap JSONL file from cached dependency outputs.

Lake's `lake build -o <file>` records input-to-output mappings only for the root
package (`verity`). When `LAKE_ARTIFACT_CACHE=true`, Lake also writes dependency
output mappings (e.g. `evmyul`) under `<LAKE_CACHE_DIR>/outputs/<pkg>/*.json`.
This helper packages those per-hash JSON files into Lake's `2026-03-17` JSONL
mapping format so `lake cache put` can upload dependency `.olean` caches too.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

CACHE_MAP_SCHEMA_VERSION = "2026-03-17"


def read_manifest_rev(manifest_path: Path, package_name: str) -> str:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    for pkg in manifest.get("packages", []):
        if pkg.get("name") == package_name:
            rev = pkg.get("rev", "")
            if isinstance(rev, str) and rev:
                return rev
    raise ValueError(f"package {package_name!r} with non-empty rev not found in {manifest_path}")


def write_cache_map_jsonl(outputs_dir: Path, out_path: Path) -> int:
    entries: list[tuple[str, object]] = []
    if outputs_dir.is_dir():
        for json_file in sorted(outputs_dir.glob("*.json")):
            input_hash = json_file.stem
            payload = json.loads(json_file.read_text(encoding="utf-8"))
            if isinstance(payload, dict) and "data" in payload:
                data = payload["data"]
            else:
                data = payload
            entries.append((input_hash, data))

    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8") as handle:
        handle.write(json.dumps(CACHE_MAP_SCHEMA_VERSION) + "\n")
        for input_hash, data in entries:
            handle.write(json.dumps([input_hash, data], separators=(",", ":")) + "\n")
    return len(entries)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--cache-dir", type=Path, required=True, help="LAKE_CACHE_DIR path")
    parser.add_argument("--package", default="evmyul", help="Dependency package cache scope")
    parser.add_argument("--output", type=Path, required=True, help="Destination .jsonl path")
    parser.add_argument(
        "--manifest",
        type=Path,
        default=Path("lake-manifest.json"),
        help="Path to lake-manifest.json (for --print-rev)",
    )
    parser.add_argument(
        "--print-rev",
        action="store_true",
        help="Print the dependency's git revision from lake-manifest.json to stdout",
    )
    args = parser.parse_args(argv)

    outputs_dir = args.cache_dir / "outputs" / args.package
    count = write_cache_map_jsonl(outputs_dir, args.output)
    if args.print_rev:
        print(read_manifest_rev(args.manifest, args.package))
    else:
        print(f"Wrote {count} mappings for {args.package} to {args.output}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
