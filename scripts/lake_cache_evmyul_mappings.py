#!/usr/bin/env python3
"""Package and fetch Lake v4.31.0 R2 cache mappings across Verity and all dependencies.

Lake's `lake build -o <file>` records input-to-output mappings only for the root
package (`verity`), and `lake cache get` skips git-URL dependencies with empty
Reservoir `scope` (`evmyul`, `mathlib`). When `LAKE_ARTIFACT_CACHE=true`, Lake
writes per-package output mappings under `<LAKE_CACHE_DIR>/outputs/<pkg>/*.json`.

This script supports both directions:
1. Upload helper (`verify.yml` on `push` to `main`): packages `<LAKE_CACHE_DIR>/outputs/<pkg>`
   into Lake `2026-03-17` JSONL maps for every dependency in `lake-manifest.json`
   so `lake cache put` uploads `evmyul`, `mathlib`, and all transitive packages to R2.
2. Bootstrap helper (`--fetch [--mappings-only]`): fetches `verity` plus every
   `lake-manifest.json` dependency mapping from Verity's public R2 endpoint
   (`lake-cache.toml`) and registers them in `<LAKE_CACHE_DIR>/outputs/<pkg>/`.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import tomllib
import urllib.error
import urllib.request
from pathlib import Path

CACHE_MAP_SCHEMA_VERSION = "2026-03-17"
CACHE_OUTPUT_SCHEMA_VERSION = "2026-02-25"
DEP_SCOPE_PREFIX = "lfglabs-dev/verity-deps"
ROOT_SCOPE_PREFIX = "lfglabs-dev/verity"


def iter_manifest_packages(manifest_path: Path) -> list[tuple[str, str]]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    packages: list[tuple[str, str]] = []
    for pkg in manifest.get("packages", []):
        name = pkg.get("name", "")
        rev = pkg.get("rev", "")
        if isinstance(name, str) and name and isinstance(rev, str) and rev:
            packages.append((name, rev))
    return packages


def read_manifest_rev(manifest_path: Path, package_name: str) -> str:
    for name, rev in iter_manifest_packages(manifest_path):
        if name == package_name:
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


def emit_all_package_mappings(
    cache_dir: Path, out_dir: Path, manifest_path: Path
) -> list[tuple[str, str, Path, int]]:
    out_dir.mkdir(parents=True, exist_ok=True)
    emitted: list[tuple[str, str, Path, int]] = []
    for pkg_name, rev in iter_manifest_packages(manifest_path):
        out_path = out_dir / f"{pkg_name}-outputs.jsonl"
        count = write_cache_map_jsonl(cache_dir / "outputs" / pkg_name, out_path)
        if count > 0:
            emitted.append((pkg_name, rev, out_path, count))
    return emitted


def parse_cache_map_jsonl(jsonl_text: str) -> list[tuple[str, object]]:
    lines = [ln.strip() for ln in jsonl_text.splitlines() if ln.strip()]
    if not lines:
        return []
    entries: list[tuple[str, object]] = []
    for line in lines[1:]:
        arr = json.loads(line)
        if not isinstance(arr, list) or len(arr) < 2:
            continue
        raw_hash, data = arr[0], arr[1]
        if isinstance(raw_hash, int):
            input_hash = f"{raw_hash:016x}"
        elif isinstance(raw_hash, str):
            input_hash = raw_hash
        else:
            continue
        entries.append((input_hash, data))
    return entries


def collect_artifact_hashes(node: object, out: set[str]) -> None:
    if isinstance(node, int) and not isinstance(node, bool):
        out.add(f"{node:016x}.art")
    elif isinstance(node, str):
        # e.g. "<16-hex>.olean" or "<16-hex>.art" -> "<16-hex>.art" inside artifacts/
        stem = node.split(".")[0]
        if len(stem) == 16 and all(c in "0123456789abcdef" for c in stem.lower()):
            if "." in node:
                ext = node.split(".", 1)[1]
                out.add(f"{stem.lower()}.{ext}")
            else:
                out.add(stem.lower())
    elif isinstance(node, list):
        for item in node:
            collect_artifact_hashes(item, out)
    elif isinstance(node, dict):
        for val in node.values():
            collect_artifact_hashes(val, out)


def register_package_mappings(
    cache_dir: Path,
    package_name: str,
    service_name: str,
    remote_scope: str,
    jsonl_text: str,
) -> list[tuple[str, object]]:
    entries = parse_cache_map_jsonl(jsonl_text)
    if not entries:
        return []
    pkg_out_dir = cache_dir / "outputs" / package_name
    pkg_out_dir.mkdir(parents=True, exist_ok=True)
    for input_hash, data in entries:
        cache_output = {
            "schemaVersion": CACHE_OUTPUT_SCHEMA_VERSION,
            "service": service_name,
            "scope": remote_scope,
            "data": data,
        }
        (pkg_out_dir / f"{input_hash}.json").write_text(
            json.dumps(cache_output, indent=2) + "\n", encoding="utf-8"
        )
    return entries


def load_cache_service_config(lake_config_path: Path) -> tuple[str, str, str]:
    cfg = tomllib.loads(lake_config_path.read_text(encoding="utf-8"))
    cache_tbl = cfg.get("cache", {})
    default_svc = cache_tbl.get("defaultService", "verity")
    for svc in cache_tbl.get("service", []):
        if svc.get("name") == default_svc:
            return (
                default_svc,
                str(svc["artifactEndpoint"]).rstrip("/"),
                str(svc["revisionEndpoint"]).rstrip("/"),
            )
    raise ValueError(f"defaultService {default_svc!r} not found in {lake_config_path}")


def read_toolchain_tag(toolchain_path: Path) -> str:
    raw = toolchain_path.read_text(encoding="utf-8").strip()
    return raw.split(":", 1)[-1].strip()


def resolve_lake_cache_dir(repo_root: Path, env: dict[str, str]) -> Path:
    explicit = env.get("LAKE_CACHE_DIR", "").strip()
    if explicit:
        return Path(explicit)
    proc = subprocess.run(
        ["lake", "env", "printenv", "LAKE_CACHE_DIR"],
        cwd=repo_root,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        return Path(proc.stdout.strip())
    return repo_root / ".lake" / "cache"


def http_get_bytes(url: str, timeout: int = 30) -> bytes | None:
    req = urllib.request.Request(url, headers={"User-Agent": "verity-lake-cache/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if resp.status == 200:
                return resp.read()
            return None
    except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError):
        return None


def _download_package_artifacts_via_lake(
    cache_dir: Path,
    manifest_path: Path,
    lake_config_path: Path,
    pkg_name: str,
    service_name: str,
    remote_scope: str,
    raw_jsonl: bytes,
) -> None:
    """Delegate eager artifact downloads to `lake cache get <jsonl>` for parallel curl -Z + hash verification."""
    ws_root = manifest_path.resolve().parent
    existing_pkg_dir = ws_root / ".lake" / "packages" / pkg_name
    has_existing = (existing_pkg_dir / "lakefile.lean").is_file() or (
        existing_pkg_dir / "lakefile.toml"
    ).is_file()

    env = os.environ.copy()
    env["LAKE_CONFIG"] = str(lake_config_path.resolve())
    env["LAKE_CACHE_DIR"] = str(cache_dir.resolve())

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        jsonl_file = tmp_path / f"{pkg_name}.jsonl"
        jsonl_file.write_bytes(raw_jsonl)
        if has_existing:
            pkg_dir = existing_pkg_dir
        else:
            pkg_dir = tmp_path / pkg_name
            pkg_dir.mkdir(parents=True, exist_ok=True)
            (pkg_dir / "lakefile.toml").write_text(f'name = "{pkg_name}"\n', encoding="utf-8")
            tc_src = ws_root / "lean-toolchain"
            if tc_src.is_file():
                (pkg_dir / "lean-toolchain").write_bytes(tc_src.read_bytes())

        proc = subprocess.run(
            [
                "lake",
                f"--dir={pkg_dir}",
                "cache",
                "get",
                str(jsonl_file),
                f"--service={service_name}",
                f"--scope={remote_scope}",
            ],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"lake cache get failed for {pkg_name} (exit {proc.returncode}):\n"
                f"{proc.stderr}{proc.stdout}"
            )


def fetch_dependency_caches(
    cache_dir: Path,
    manifest_path: Path,
    lake_config_path: Path,
    toolchain_tag: str,
    mappings_only: bool = True,
) -> dict[str, int]:
    service_name, _, revision_endpoint = load_cache_service_config(lake_config_path)
    counts: dict[str, int] = {}
    for pkg_name, rev in iter_manifest_packages(manifest_path):
        remote_scope = f"{DEP_SCOPE_PREFIX}/{pkg_name}/{toolchain_tag}"
        rev_url = f"{revision_endpoint}/{remote_scope}/{rev}.jsonl"
        raw = http_get_bytes(rev_url)
        if raw is None:
            continue
        entries = register_package_mappings(
            cache_dir=cache_dir,
            package_name=pkg_name,
            service_name=service_name,
            remote_scope=remote_scope,
            jsonl_text=raw.decode("utf-8"),
        )
        counts[pkg_name] = len(entries)
        if not mappings_only and entries:
            _download_package_artifacts_via_lake(
                cache_dir=cache_dir,
                manifest_path=manifest_path,
                lake_config_path=lake_config_path,
                pkg_name=pkg_name,
                service_name=service_name,
                remote_scope=remote_scope,
                raw_jsonl=raw,
            )
    return counts


def fetch_workspace_cache(
    repo_root: Path,
    lake_config_path: Path | None = None,
    mappings_only: bool = True,
) -> dict[str, int]:
    cfg_path = (lake_config_path or (repo_root / "lake-cache.toml")).resolve()
    toolchain_tag = read_toolchain_tag(repo_root / "lean-toolchain")
    mode_args = ["--mappings-only"] if mappings_only else []

    base_env = os.environ.copy()
    base_env.setdefault("LAKE_ARTIFACT_CACHE", "true")
    base_env.setdefault("LAKE_RESTORE_ARTIFACTS", "true")

    # 1. Materialize .lake/packages at pinned manifest revs + fetch Reservoir mappings best-effort
    reservoir_env = {k: v for k, v in base_env.items() if k != "LAKE_CONFIG"}
    subprocess.run(
        ["lake", "cache", "get", *mode_args],
        cwd=repo_root,
        env=reservoir_env,
        check=False,
    )

    # 2. Fetch root `verity` mappings/artifacts from R2 (with Lake's --max-revs backtracking)
    r2_env = base_env.copy()
    r2_env["LAKE_CONFIG"] = str(cfg_path)
    subprocess.run(
        [
            "lake",
            "cache",
            "get",
            f"--scope={ROOT_SCOPE_PREFIX}/{toolchain_tag}",
            *mode_args,
        ],
        cwd=repo_root,
        env=r2_env,
        check=False,
    )

    # 3. Fetch all pinned dependency mappings (`evmyul`, `mathlib`, and transitive packages) from R2
    cache_dir = resolve_lake_cache_dir(repo_root, r2_env)
    dep_counts = fetch_dependency_caches(
        cache_dir=cache_dir,
        manifest_path=repo_root / "lake-manifest.json",
        lake_config_path=cfg_path,
        toolchain_tag=toolchain_tag,
        mappings_only=mappings_only,
    )
    if dep_counts:
        summary = ", ".join(f"{k}={v}" for k, v in dep_counts.items())
        print(f"Registered R2 dependency cache mappings: {summary}", file=sys.stderr)
    return dep_counts


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--fetch", action="store_true", help="Fetch verity + dependency caches from R2")
    parser.add_argument(
        "--mappings-only",
        action="store_true",
        help="With --fetch, download only input-to-output mappings (artifacts fetched on demand by lake build)",
    )
    parser.add_argument("--repo-root", type=Path, default=Path("."), help="Verity workspace root")
    parser.add_argument("--lake-config", type=Path, default=None, help="Path to lake-cache.toml")
    parser.add_argument("--cache-dir", type=Path, help="LAKE_CACHE_DIR path (upload packaging mode)")
    parser.add_argument("--package", default="evmyul", help="Single dependency package cache scope")
    parser.add_argument("--output", type=Path, help="Single destination .jsonl path")
    parser.add_argument("--output-dir", type=Path, help="Directory for all dependency .jsonl files")
    parser.add_argument(
        "--emit-tsv",
        action="store_true",
        help="With --output-dir, print '<pkg>\\t<rev>\\t<jsonl_path>' lines for non-empty dependency maps",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        default=Path("lake-manifest.json"),
        help="Path to lake-manifest.json",
    )
    parser.add_argument(
        "--print-rev",
        action="store_true",
        help="Print the dependency's git revision from lake-manifest.json to stdout",
    )
    args = parser.parse_args(argv)

    if args.fetch:
        fetch_workspace_cache(
            repo_root=args.repo_root.resolve(),
            lake_config_path=args.lake_config,
            mappings_only=args.mappings_only,
        )
        return 0

    if args.cache_dir is None:
        parser.error("--cache-dir is required unless --fetch is set")

    if args.output_dir is not None:
        emitted = emit_all_package_mappings(args.cache_dir, args.output_dir, args.manifest)
        if args.emit_tsv:
            for pkg_name, rev, out_path, _ in emitted:
                print(f"{pkg_name}\t{rev}\t{out_path}")
        else:
            for pkg_name, _, out_path, count in emitted:
                print(f"Wrote {count} mappings for {pkg_name} to {out_path}", file=sys.stderr)
        return 0

    if args.output is None:
        parser.error("--output or --output-dir is required in upload packaging mode")

    outputs_dir = args.cache_dir / "outputs" / args.package
    count = write_cache_map_jsonl(outputs_dir, args.output)
    if args.print_rev:
        print(read_manifest_rev(args.manifest, args.package))
    else:
        print(f"Wrote {count} mappings for {args.package} to {args.output}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
