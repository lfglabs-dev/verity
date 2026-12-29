#!/usr/bin/env python3
"""`verity init`: scaffold a Verity Lean project inside an existing repository (#3131).

Run it from the root of the repository that should hold the proofs:

    curl -fsSL https://raw.githubusercontent.com/lfglabs-dev/verity/main/scripts/verity_init.py -o /tmp/verity_init.py && python3 /tmp/verity_init.py --mode native
    python3 /path/to/verity/scripts/verity_init.py --mode import --sol src/Token.sol

It writes a self-contained Lake package into `verity/` (or `--dir`):

* `lean-toolchain` matching the pinned Verity revision;
* `lakefile.toml` requiring Verity at `--rev` (default: the latest snapshot release
  from `latest.json`; fallback: current `main`, printed as such). Import mode
  requires the Mathlib/EvmYul-free `packages/verity-core` subpackage unless
  `--full`; native mode always requires the full root `verity` package, because
  `verity_contract` elaborates against `Contracts.Common` (EvmYul/Mathlib-backed);
* `lake-cache.toml` (Verity's public R2 `.olean` cache endpoints);
* a starter `.lean` file: a tiny `verity_contract` (native mode) or a
  `solidity_import` of a sample or the given Solidity contract (import mode);
* `.gitignore` for `.lake/`.

Then (unless `--no-install`) it runs `lake update`, `lake exe cache get` (Mathlib's
prebuilt `.olean`s) for the full package, and, in import mode only, installs the
checksum-pinned `solc` with the pinned Verity's `scripts/setup_solc_import.py`.
Native mode never installs `solc` or builds the importer. Existing files are never
overwritten without `--force`.

The script is standard-library only so that it runs from `curl ... | python3 -`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

try:  # Python >= 3.11
    import tomllib
except ModuleNotFoundError:  # pragma: no cover - exercised only on old interpreters
    tomllib = None  # type: ignore[assignment]

DEFAULT_REPO = "https://github.com/lfglabs-dev/verity.git"
DEFAULT_LATEST_JSON = "https://github.com/lfglabs-dev/verity/releases/latest/download/latest.json"
CORE_SUBDIR = "packages/verity-core"
DEFAULT_DIR = "verity"
USER_AGENT = "verity-init"

# Pinned solc releases the importer accepts (kept equal to
# `scripts/setup_solc_import.py` RELEASES by `scripts/test_verity_init.py`).
SOLC_LONG_VERSIONS: dict[str, str] = {
    "0.7.6": "0.7.6+commit.7338295f",
    "0.8.10": "0.8.10+commit.fc410830",
    "0.8.19": "0.8.19+commit.7dd6d404",
    "0.8.20": "0.8.20+commit.a1b79de6",
    "0.8.24": "0.8.24+commit.e11b9ed9",
    "0.8.26": "0.8.26+commit.8a97fa7a",
    "0.8.27": "0.8.27+commit.40a35a09",
    "0.8.28": "0.8.28+commit.7893614a",
    "0.8.30": "0.8.30+commit.73712a01",
    "0.8.33": "0.8.33+commit.64118f21",
    "0.8.34": "0.8.34+commit.80d5c536",
    "0.8.35": "0.8.35+commit.47b9dedd",
    "0.8.38": "0.8.38+commit.1835d247",
}
DEFAULT_SOLC = "0.8.34"

# Latest `evmVersion` each pinned solc accepts in the importer
# (`Compiler/SolidityImport/Profile.lean`), oldest fork first.
EVM_FORKS = [
    "homestead", "tangerineWhistle", "spuriousDragon", "byzantium", "constantinople",
    "petersburg", "istanbul", "berlin", "london", "paris", "shanghai", "cancun",
    "prague", "osaka", "amsterdam",
]
SOLC_MAX_EVM: dict[str, str] = {
    "0.7.6": "istanbul",
    "0.8.10": "london",
    "0.8.19": "paris",
    "0.8.20": "shanghai",
    "0.8.24": "cancun",
    "0.8.26": "cancun",
    "0.8.27": "prague",
    "0.8.28": "prague",
    "0.8.30": "prague",
    "0.8.33": "osaka",
    "0.8.34": "osaka",
    "0.8.35": "amsterdam",
    "0.8.38": "osaka",
}
# Foundry's default EVM target when `evm_version` is unset (forge >= 1.0).
FOUNDRY_DEFAULT_EVM = "prague"

# Fallback copy of the repository's `lake-cache.toml` (used only when the pinned
# revision's copy cannot be downloaded; kept equal by `scripts/test_verity_init.py`).
LAKE_CACHE_TOML_FALLBACK = """\
# Verity public Lake artifact cache (Cloudflare R2 via https://verity.lfg.rs).
#
# Usage (unauthenticated public HTTPS reads; no credentials required):
#   LAKE_CONFIG=./lake-cache.toml lake cache get --scope=lfglabs-dev/verity/v4.37.1 --mappings-only
#
# Lake's built-in `reservoir` service remains registered for Mathlib/dependencies:
#   lake cache get --mappings-only

[cache]
defaultService = "verity"

[[cache.service]]
name = "verity"
kind = "s3"
artifactEndpoint = "https://verity.lfg.rs/a0"
revisionEndpoint = "https://verity.lfg.rs/r0"
"""

SAMPLE_SOLIDITY = """\
// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// Sample contract written by `verity init --mode import`.
/// Replace it (or rerun with `--sol path/to/Contract.sol`) to import your own code.
contract Counter {
    uint256 public count;

    function increment() external {
        count += 1;
    }

    function get() external view returns (uint256) {
        return count;
    }
}
"""

Fetch = Callable[[str], "bytes | None"]
LsRemote = Callable[[str, str], "str | None"]


class InitError(Exception):
    """A user-facing failure: printed as `error: ...` with exit status 1."""


# ---------------------------------------------------------------------------
# Network helpers (injected in tests)
# ---------------------------------------------------------------------------


def http_fetch(url: str) -> bytes | None:
    """GET `url`; `None` on 404 or any network failure (callers fall back)."""
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            return response.read()
    except (urllib.error.URLError, OSError, ValueError):
        return None


def git_ls_remote(repo: str, ref: str) -> str | None:
    """Commit SHA `ref` points to in `repo`, or `None`."""
    try:
        out = subprocess.run(
            ["git", "ls-remote", repo, ref],
            check=True, capture_output=True, text=True, timeout=60,
        ).stdout
    except (OSError, subprocess.SubprocessError):
        return None
    for line in out.splitlines():
        sha, _, name = line.partition("\t")
        if name.strip() == ref and re.fullmatch(r"[0-9a-f]{40}", sha):
            return sha
    return None


def raw_url(repo: str, rev: str, path: str) -> str | None:
    """`raw.githubusercontent.com` URL of `path` at `rev`, for GitHub repositories."""
    m = re.fullmatch(r"https://github\.com/([^/]+)/([^/]+?)(?:\.git)?/?", repo)
    if not m:
        return None
    return f"https://raw.githubusercontent.com/{m.group(1)}/{m.group(2)}/{rev}/{path}"


# ---------------------------------------------------------------------------
# Revision / toolchain resolution
# ---------------------------------------------------------------------------

TOOLCHAIN_RE = re.compile(r"leanprover/lean4:v?[0-9][0-9A-Za-z.\-]*")
SHA_RE = re.compile(r"[0-9a-f]{40}")
REV_RE = re.compile(r"[0-9A-Za-z][0-9A-Za-z._/\-]*")


@dataclass
class Pin:
    rev: str
    toolchain: str
    source: str  # human-readable provenance, printed and written as a comment
    sha: str | None = None
    is_release: bool = False
    warnings: list[str] = field(default_factory=list)


def parse_latest_json(payload: bytes) -> dict[str, str]:
    """Validate the snapshot release `latest.json` (`tag`, `sha`, `toolchain`)."""
    try:
        data = json.loads(payload.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise InitError(f"latest.json is not valid JSON: {exc}") from exc
    if not isinstance(data, dict):
        raise InitError("latest.json must be a JSON object")
    tag, sha, toolchain = data.get("tag"), data.get("sha"), data.get("toolchain")
    if not isinstance(tag, str) or not REV_RE.fullmatch(tag):
        raise InitError(f"latest.json has no usable `tag`: {tag!r}")
    if not isinstance(sha, str) or not SHA_RE.fullmatch(sha):
        raise InitError(f"latest.json has no 40-hex `sha`: {sha!r}")
    if not isinstance(toolchain, str) or not TOOLCHAIN_RE.fullmatch(toolchain.strip()):
        raise InitError(f"latest.json has no `leanprover/lean4:...` `toolchain`: {toolchain!r}")
    return {"tag": tag, "sha": sha, "toolchain": toolchain.strip()}


def read_latest_json(location: str, fetch: Fetch) -> bytes | None:
    if re.match(r"https?://", location):
        return fetch(location)
    path = Path(location).expanduser()
    return path.read_bytes() if path.is_file() else None


def fetch_toolchain(repo: str, rev: str, full: bool, fetch: Fetch) -> str | None:
    path = "lean-toolchain" if full else f"{CORE_SUBDIR}/lean-toolchain"
    url = raw_url(repo, rev, path)
    if url is None:
        return None
    payload = fetch(url)
    if payload is None:
        return None
    text = payload.decode("utf-8", errors="replace").strip()
    return text if TOOLCHAIN_RE.fullmatch(text) else None


def resolve_pin(
    *,
    repo: str,
    rev: str | None,
    toolchain: str | None,
    full: bool,
    latest_json: str,
    fetch: Fetch,
    ls_remote: LsRemote,
) -> Pin:
    """Pick the Verity revision and Lean toolchain to pin.

    Order: explicit `--rev`; else the latest snapshot release (`latest.json`);
    else current `main` (with a printed warning: not a release). The toolchain is
    `--toolchain`, else the release's, else the pinned revision's `lean-toolchain`.
    """
    if toolchain is not None and not TOOLCHAIN_RE.fullmatch(toolchain):
        raise InitError(f"--toolchain must look like leanprover/lean4:v4.36.0, got {toolchain!r}")
    warnings: list[str] = []
    if rev is not None:
        if not REV_RE.fullmatch(rev):
            raise InitError(f"--rev is not a git revision: {rev!r}")
        pin = Pin(rev=rev, toolchain="", source=f"explicit --rev {rev}",
                  sha=rev if SHA_RE.fullmatch(rev) else None)
    else:
        payload = read_latest_json(latest_json, fetch)
        if payload is not None:
            latest = parse_latest_json(payload)
            pin = Pin(rev=latest["tag"], toolchain=latest["toolchain"], sha=latest["sha"],
                      source=f"latest Verity release {latest['tag']} ({latest['sha']}) from {latest_json}",
                      is_release=True)
        else:
            sha = ls_remote(repo, "refs/heads/main")
            if sha is None:
                raise InitError(
                    f"no Verity release found at {latest_json} and `git ls-remote {repo} main` failed; "
                    "pass --rev <tag-or-sha>"
                )
            pin = Pin(rev=sha, toolchain="", sha=sha,
                      source=f"current main of {repo} at {sha} (no release found at {latest_json})")
            warnings.append(
                f"no published Verity release (latest.json) was found; pinning the current `main` commit {sha}. "
                "It is not a snapshot release and may have no prebuilt R2 cache; pass --rev to choose."
            )
    if toolchain is not None:
        pin.toolchain = toolchain
    elif not pin.toolchain:
        found = fetch_toolchain(repo, pin.rev, full, fetch)
        if found is None:
            raise InitError(
                f"cannot read lean-toolchain of {repo} at {pin.rev}; pass --toolchain leanprover/lean4:vX.Y.Z"
            )
        pin.toolchain = found
    pin.warnings = warnings
    return pin


# ---------------------------------------------------------------------------
# Project detection
# ---------------------------------------------------------------------------


@dataclass
class FoundryProfile:
    solc: str | None = None  # short version (e.g. "0.8.24") when pinned in foundry.toml
    evm_version: str | None = None
    via_ir: bool = False
    optimizer: bool = False
    optimizer_runs: int = 200
    bytecode_hash: str = "ipfs"
    src: str = "src"
    notes: list[str] = field(default_factory=list)


def detect_foundry(root: Path) -> FoundryProfile | None:
    """`[profile.default]` of `root/foundry.toml`, or `None` when it is not a Foundry project."""
    path = root / "foundry.toml"
    if not path.is_file():
        return None
    profile = FoundryProfile()
    if tomllib is None:
        profile.notes.append("Python < 3.11: foundry.toml not parsed; review the solc profile by hand")
        return profile
    try:
        data = tomllib.loads(path.read_text(encoding="utf-8"))
    except (tomllib.TOMLDecodeError, UnicodeDecodeError) as exc:
        profile.notes.append(f"foundry.toml not parsed ({exc}); review the solc profile by hand")
        return profile
    section = data.get("profile", {}).get("default") if isinstance(data.get("profile"), dict) else None
    if not isinstance(section, dict):
        section = data.get("default") if isinstance(data.get("default"), dict) else {}
    solc = section.get("solc_version", section.get("solc"))
    if isinstance(solc, str):
        m = re.fullmatch(r"v?(\d+\.\d+\.\d+)", solc.strip())
        if m:
            profile.solc = m.group(1)
        else:
            profile.notes.append(f"foundry.toml solc {solc!r} is not an exact version")
    if isinstance(section.get("evm_version"), str):
        profile.evm_version = section["evm_version"]
    if isinstance(section.get("via_ir"), bool):
        profile.via_ir = section["via_ir"]
    if isinstance(section.get("optimizer"), bool):
        profile.optimizer = section["optimizer"]
    if isinstance(section.get("optimizer_runs"), int):
        profile.optimizer_runs = section["optimizer_runs"]
    if isinstance(section.get("bytecode_hash"), str):
        profile.bytecode_hash = section["bytecode_hash"]
    if isinstance(section.get("src"), str):
        profile.src = section["src"].strip("/") or "src"
    return profile


def lean_ident(name: str, fallback: str = "VerityProject") -> str:
    """UpperCamelCase Lean identifier from a directory name (`my-token` -> `MyToken`)."""
    parts = [p for p in re.split(r"[^0-9A-Za-z]+", name) if p]
    ident = "".join(p[:1].upper() + p[1:] for p in parts)
    if not ident or not ident[0].isalpha():
        ident = fallback + ident
    return ident


# Top-level module namespaces of Verity and its dependencies; a starter library
# with one of these names would shadow them.
RESERVED_LIBS = {"Verity", "Compiler", "Contracts", "EvmYul", "Mathlib", "Lean", "Init", "Std", "Lake",
                 "Batteries", "Aesop", "Qq", "Plausible", "ProofWidgets", "Cli"}


def native_needs_full(mode: str) -> bool:
    """`verity_contract` output references `Contracts.Common` (EvmYul/Mathlib-backed), which
    `packages/verity-core` does not ship, so native projects need the full package."""
    return mode == "native"


def default_lib_name(root: Path) -> str:
    lib = lean_ident(root.resolve().name)
    return lib + "Proofs" if lib in RESERVED_LIBS else lib


def resolve_mode(mode: str, foundry: FoundryProfile | None) -> str:
    if mode == "auto":
        return "import" if foundry is not None else "native"
    return mode


# ---------------------------------------------------------------------------
# File generation
# ---------------------------------------------------------------------------


@dataclass
class Scaffold:
    root: Path
    project_dir: Path
    mode: str
    full: bool
    lib: str
    pin: Pin
    repo: str
    foundry: FoundryProfile | None
    solc: str | None = None
    files: dict[str, str] = field(default_factory=dict)  # path relative to project_dir -> content
    notes: list[str] = field(default_factory=list)

    @property
    def package_name(self) -> str:
        return "verity" if self.full else "verity-core"


def toml_str(value: str) -> str:
    return json.dumps(value)  # a JSON string literal is a valid TOML basic string


def render_lakefile(s: Scaffold, input_dir: tuple[str, str] | None) -> str:
    lines = [
        "# Generated by `verity init` (scripts/verity_init.py).",
        f"# Verity pin: {s.pin.source}",
        f"name = {toml_str(s.lib.lower())}",
        f"defaultTargets = [{toml_str(s.lib)}]",
        "",
        "[[require]]",
        f"name = {toml_str(s.package_name)}",
        f"git = {toml_str(s.repo)}",
        f"rev = {toml_str(s.pin.rev)}",
    ]
    if not s.full:
        lines.append(f"subDir = {toml_str(CORE_SUBDIR)}")
    lines += ["", "[[lean_lib]]", f"name = {toml_str(s.lib)}"]
    if input_dir is not None:
        name, path = input_dir
        lines.append(f"needs = [{toml_str(name)}]")
        lines += [
            "",
            "# Editing a Solidity source rebuilds the `solidity_import`.",
            "[[input_dir]]",
            f"name = {toml_str(name)}",
            f"path = {toml_str(path)}",
            "text = true",
            'filter = {extension = ["sol"]}',
        ]
    return "\n".join(lines) + "\n"


def render_native_starter(lib: str) -> str:
    return f"""\
import Contracts.Common

/-!
Starter Verity contract generated by `verity init --mode native`.
Build it with `lake build`; see https://github.com/lfglabs-dev/verity for the
`verity_contract` language and proof library.
-/

namespace {lib}

open Verity hiding pure bind
open Verity.EVM.Uint256
open Verity.Stdlib.Math

verity_contract Counter where
  storage
    count : Uint256 := slot 0

  function increment () : Unit := do
    let current ← getStorage count
    setStorage count (add current 1)

  function getCount () : Uint256 := do
    let current ← getStorage count
    return current

end {lib}
"""


def solc_profile(s: Scaffold) -> tuple[str, str, list[str]]:
    """(solc version, `solidity_profile` body, review notes) for import mode."""
    notes: list[str] = []
    f = s.foundry
    version = s.solc
    if version is None and f is not None and f.solc is not None:
        if f.solc in SOLC_LONG_VERSIONS:
            version = f.solc
        else:
            notes.append(
                f"foundry.toml pins solc {f.solc}, which the importer does not pin; using {DEFAULT_SOLC} "
                f"(pinned: {', '.join(SOLC_LONG_VERSIONS)})"
            )
    version = version or DEFAULT_SOLC
    if version not in SOLC_LONG_VERSIONS:
        raise InitError(f"--solc {version} is not a pinned importer release ({', '.join(SOLC_LONG_VERSIONS)})")
    max_evm = SOLC_MAX_EVM[version]
    if f is not None and f.evm_version is not None:
        evm = f.evm_version
    else:
        evm = FOUNDRY_DEFAULT_EVM if f is not None else "osaka"
        if EVM_FORKS.index(evm) > EVM_FORKS.index(max_evm):
            evm = max_evm
    if evm in EVM_FORKS and EVM_FORKS.index(evm) > EVM_FORKS.index(max_evm):
        notes.append(f"evmVersion {evm} exceeds what solc {version} accepts in the importer (max {max_evm})")
    via_ir = f.via_ir if f is not None else False
    if version == "0.8.10" and via_ir:
        notes.append("solc 0.8.10 requires viaIR := false in the importer")
    runs = (f.optimizer_runs if f.optimizer else None) if f is not None else None
    bytecode_hash = f.bytecode_hash if f is not None else "none"
    body = "\n".join([
        f'  solc := "{SOLC_LONG_VERSIONS[version]}"',
        f'  evmVersion := "{evm}"',
        f"  viaIR := {'true' if via_ir else 'false'}",
        f"  optimizerRuns := {'some ' + str(runs) if runs is not None else 'none'}   -- none = optimizer off",
        f'  bytecodeHash := "{bytecode_hash}"',
    ])
    return version, body, notes


def render_import_starter(lib: str, profile_body: str, source_note: str, from_dir: str, entry: str,
                          contract: str) -> str:
    return f"""\
import Compiler.SolidityImport.Import

/-!
Starter `solidity_import` generated by `verity init --mode import`.
{source_note}
The profile must match how the deployed bytecode is built (`forge config --json`).
`lake build` elaborates the import with the pinned `solc` in `.lake/solidity-import/`.
-/

namespace {lib}

solidity_profile build where
{profile_body}

solidity_import imported from {json.dumps(from_dir)} entry {json.dumps(entry)} using build
  contract {contract}

end {lib}
"""


def rel_posix(target: Path, start: Path) -> str:
    return Path(os.path.relpath(target, start)).as_posix()


def build_scaffold(
    *,
    root: Path,
    project_dir: Path,
    mode: str,
    full: bool,
    lib: str,
    pin: Pin,
    repo: str,
    foundry: FoundryProfile | None,
    sol: str | None,
    contract: str | None,
    solc: str | None,
    lake_cache_toml: str,
) -> Scaffold:
    """Compute every file to write (pure: no filesystem writes)."""
    if not re.fullmatch(r"[A-Z][0-9A-Za-z_]*", lib):
        raise InitError(f"--name must be an UpperCamelCase Lean identifier, got {lib!r}")
    if lib in RESERVED_LIBS:
        raise InitError(f"--name {lib} collides with a Verity library; choose another name")
    full = full or native_needs_full(mode)
    s = Scaffold(root=root, project_dir=project_dir, mode=mode, full=full, lib=lib, pin=pin, repo=repo,
                 foundry=foundry, solc=solc)
    if foundry is not None:
        s.notes.extend(foundry.notes)
    input_dir: tuple[str, str] | None = None
    if mode == "native":
        if sol is not None or contract is not None or solc is not None:
            raise InitError("--sol/--contract/--solc only apply to --mode import")
        starter = render_native_starter(lib)
    elif mode == "import":
        version, profile_body, notes = solc_profile(s)
        s.solc = version
        s.notes.extend(notes)
        if sol is None:
            s.files["solidity/Counter.sol"] = SAMPLE_SOLIDITY
            from_dir, entry, name = "solidity", "Counter.sol", contract or "Counter"
            source_note = "It imports the sample `solidity/Counter.sol`; rerun with `--sol <path>` for your own contract."
            input_dir = ("soliditySources", "solidity")
        else:
            sol_path = (root / sol).resolve()
            if not sol_path.is_file() or sol_path.suffix != ".sol":
                raise InitError(f"--sol {sol} is not a .sol file under {root}")
            try:
                entry = sol_path.relative_to(root.resolve()).as_posix()
            except ValueError as exc:
                raise InitError(f"--sol {sol} must be inside {root}") from exc
            from_dir = rel_posix(root.resolve(), project_dir.resolve())
            name = contract or sol_path.stem
            source_note = f"It imports contract `{name}` from `{entry}` (project root `{from_dir}`)."
            if foundry is not None and (root / foundry.src).is_dir() and (
                    entry == foundry.src or entry.startswith(foundry.src + "/")):
                watch = rel_posix((root / foundry.src).resolve(), project_dir.resolve())
            else:
                watch = rel_posix(sol_path.parent, project_dir.resolve())
            input_dir = ("soliditySources", watch)
        if not re.fullmatch(r"[A-Za-z_$][0-9A-Za-z_$]*", name):
            raise InitError(f"--contract must be a Solidity identifier, got {name!r}")
        starter = render_import_starter(lib, profile_body, source_note, from_dir, entry, name)
    else:
        raise InitError(f"unknown mode {mode!r}")
    s.files["lean-toolchain"] = pin.toolchain + "\n"
    s.files["lakefile.toml"] = render_lakefile(s, input_dir)
    s.files["lake-cache.toml"] = lake_cache_toml if lake_cache_toml.endswith("\n") else lake_cache_toml + "\n"
    s.files[f"{lib}.lean"] = f"import {lib}.Starter\n"
    s.files[f"{lib}/Starter.lean"] = starter
    s.files[".gitignore"] = ".lake/\n"
    return s


def conflicts(s: Scaffold) -> list[Path]:
    return [s.project_dir / rel for rel in s.files if (s.project_dir / rel).exists()]


def write_scaffold(s: Scaffold, force: bool) -> list[Path]:
    existing = conflicts(s)
    if existing and not force:
        listed = "\n  ".join(str(p) for p in existing)
        raise InitError(f"refusing to overwrite existing files (pass --force):\n  {listed}")
    written = []
    for rel, content in s.files.items():
        path = s.project_dir / rel
        if path.is_dir():
            raise InitError(f"{path} is a directory")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        written.append(path)
    return written


# ---------------------------------------------------------------------------
# Install steps
# ---------------------------------------------------------------------------


def install_steps(s: Scaffold) -> list[list[str]]:
    """Commands run in `project_dir` after writing (no `solc` in native mode)."""
    steps = [["lake", "update"]]
    if s.full:
        steps.append(["lake", "exe", "cache", "get"])  # Mathlib's prebuilt .oleans
    if s.mode == "import":
        script = f".lake/packages/{s.package_name}/scripts/setup_solc_import.py"
        steps.append([sys.executable or "python3", script, "--version", s.solc or DEFAULT_SOLC,
                      "--output", f".lake/solidity-import/solc-{s.solc or DEFAULT_SOLC}"])
    # Register Verity's prebuilt `.olean` mappings (R2, published by `lake-r2-cache.yml`)
    # for the pinned revision. Best-effort: exits 0 and lets Lake build when nothing is
    # published; `LAKE_CONFIG=./lake-cache.toml lake build` downloads artifacts on demand.
    fetch = f".lake/packages/{s.package_name}/scripts/lake_cache_evmyul_mappings.py"
    steps.append([sys.executable or "python3", fetch, "--fetch", "--mappings-only"])
    return steps


# Marker of the consumer-aware fetch script (`scripts/lake_cache_evmyul_mappings.py`).
# Revisions without it predate consumer support: their script treats the consumer
# project as the Verity checkout, so `verity init` skips the step for them.
CONSUMER_FETCH_MARKER = "def plan_root_fetches("


def fetch_supported(project_dir: Path, cmd: list[str]) -> bool:
    script = next((part for part in cmd if part.endswith("lake_cache_evmyul_mappings.py")), None)
    if script is None:
        return True
    path = project_dir / script
    try:
        return CONSUMER_FETCH_MARKER in path.read_text(encoding="utf-8")
    except OSError:
        return False


def quiet_run(cmd: list[str], cwd: Path) -> int:
    """Run a best-effort step, showing its output only when it fails (Lake prints
    `error: ... no outputs found` for every unpublished map, which is expected)."""
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    lines = [line for line in (proc.stderr or "").splitlines() if line.startswith("Registered ")]
    for line in lines:
        print(f"  {line}")
    if proc.returncode != 0:
        tail = ((proc.stdout or "") + (proc.stderr or "")).strip().splitlines()[-15:]
        for line in tail:
            print(f"  | {line}", file=sys.stderr)
    elif not lines:
        print("  no prebuilt .oleans published for this revision yet; `lake build` compiles Verity locally")
    return proc.returncode


def is_cache_fetch(cmd: list[str]) -> bool:
    """The R2 mapping fetch is an optimisation: its failure never aborts `verity init`."""
    return any(part.endswith("lake_cache_evmyul_mappings.py") for part in cmd)


def next_steps(s: Scaffold, installed: bool) -> str:
    rel = rel_posix(s.project_dir.resolve(), Path.cwd().resolve())
    lines = ["Next steps:", f"  cd {rel}"]
    if not installed:
        lines += [f"  {' '.join(cmd)}" for cmd in install_steps(s)]
    lines.append("  LAKE_CONFIG=./lake-cache.toml lake build   # downloads prebuilt .oleans when published for this rev")
    if s.mode == "native":
        lines.append(f"  edit {s.lib}/Starter.lean (a `verity_contract`), then prove properties about it")
    else:
        lines.append(f"  edit {s.lib}/Starter.lean: add `function name(types)` clauses to select roots;")
        lines.append("  `#eval IO.println imported.report.toText` shows what was imported")
    lines.append("  commit lean-toolchain, lakefile.toml, lake-manifest.json, lake-cache.toml and the .lean files")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="verity init",
        description="Scaffold a Verity Lean project inside an existing repository.",
    )
    parser.add_argument("--mode", choices=("auto", "native", "import"), default="auto",
                        help="native: write Verity contracts (no importer, no solc); import: Solidity import; "
                             "auto (default): import when foundry.toml exists, else native")
    parser.add_argument("--root", type=Path, default=Path("."), help="repository root (default: .)")
    parser.add_argument("--dir", default=DEFAULT_DIR, help="project directory under --root (default: verity)")
    parser.add_argument("--rev", help="Verity tag or commit (default: latest release from latest.json, "
                                      "else current main)")
    parser.add_argument("--full", action="store_true",
                        help="import mode: require the full root `verity` package (Mathlib/EvmYul proofs) instead "
                             "of verity-core (native mode always uses the full package)")
    parser.add_argument("--toolchain", help="override lean-toolchain (default: the pinned Verity's)")
    parser.add_argument("--name", help="Lean library name (default: UpperCamelCase of the repository directory)")
    parser.add_argument("--sol", help="import mode: Solidity file to import, relative to --root "
                                      "(default: write a sample Counter.sol)")
    parser.add_argument("--contract", help="import mode: contract name (default: the --sol file stem)")
    parser.add_argument("--solc", help=f"import mode: pinned solc version (default: foundry.toml's, else {DEFAULT_SOLC})")
    parser.add_argument("--repo", default=DEFAULT_REPO, help=argparse.SUPPRESS)
    parser.add_argument("--latest-json", default=DEFAULT_LATEST_JSON,
                        help="URL or file of the snapshot release latest.json")
    parser.add_argument("--force", action="store_true", help="overwrite existing files")
    parser.add_argument("--no-install", action="store_true",
                        help="only write files; skip `lake update` and the solc install")
    parser.add_argument("--dry-run", action="store_true", help="print the plan, write nothing")
    return parser.parse_args(argv)


def run(argv: list[str] | None = None, *, fetch: Fetch = http_fetch, ls_remote: LsRemote = git_ls_remote,
        runner: Callable[[list[str], Path], int] | None = None) -> int:
    args = parse_args(argv)
    root = args.root.expanduser()
    if not root.is_dir():
        raise InitError(f"--root {root} is not a directory")
    project_dir = root / args.dir
    if project_dir.resolve() == root.resolve():
        raise InitError("--dir must be a subdirectory of --root (Verity is scaffolded next to your code)")
    foundry = detect_foundry(root)
    mode = resolve_mode(args.mode, foundry)
    full = args.full or native_needs_full(mode)
    kind = "Foundry" if foundry is not None else "non-Foundry"
    print(f"verity init: {kind} repository at {root.resolve()}; mode {mode}; package "
          f"{'verity (full)' if full else 'verity-core'}; project dir {project_dir}")
    if full and not args.full:
        print("note: native mode requires the full `verity` package (`verity_contract` elaborates against "
              "`Contracts.Common`, which needs EvmYul/Mathlib); Mathlib's prebuilt cache is fetched with "
              "`lake exe cache get`", file=sys.stderr)
    pin = resolve_pin(repo=args.repo, rev=args.rev, toolchain=args.toolchain, full=full,
                      latest_json=args.latest_json, fetch=fetch, ls_remote=ls_remote)
    for warning in pin.warnings:
        print(f"warning: {warning}", file=sys.stderr)
    print(f"verity init: pinning Verity {pin.rev} ({pin.source}); toolchain {pin.toolchain}")
    cache_url = raw_url(args.repo, pin.rev, "lake-cache.toml")
    cache_payload = fetch(cache_url) if cache_url else None
    lake_cache = cache_payload.decode("utf-8") if cache_payload else LAKE_CACHE_TOML_FALLBACK
    lib = args.name or default_lib_name(root)
    s = build_scaffold(root=root, project_dir=project_dir, mode=mode, full=full, lib=lib, pin=pin,
                       repo=args.repo, foundry=foundry, sol=args.sol, contract=args.contract, solc=args.solc,
                       lake_cache_toml=lake_cache)
    for note in s.notes:
        print(f"note: {note}", file=sys.stderr)
    if args.dry_run:
        for rel in s.files:
            exists = " (exists)" if (project_dir / rel).exists() else ""
            print(f"would write {project_dir / rel}{exists}")
        for cmd in ([] if args.no_install else install_steps(s)):
            print(f"would run in {project_dir}: {' '.join(cmd)}")
        return 0
    for path in write_scaffold(s, args.force):
        print(f"wrote {path}")
    installed = False
    if not args.no_install:
        if shutil.which("lake") is None and runner is None:
            print("note: `lake` not found on PATH (install elan: https://github.com/leanprover/elan); "
                  "skipping install steps", file=sys.stderr)
        else:
            run_cmd = runner or (lambda cmd, cwd: subprocess.run(cmd, cwd=cwd).returncode)
            for cmd in install_steps(s):
                if is_cache_fetch(cmd) and not fetch_supported(project_dir, cmd):
                    print(f"note: Verity {pin.rev} predates the downstream .olean cache; skipping it "
                          "(`lake build` compiles Verity locally)", file=sys.stderr)
                    continue
                print(f"+ (cd {project_dir} && {' '.join(cmd)})")
                step = quiet_run if (is_cache_fetch(cmd) and runner is None) else run_cmd
                code = step(cmd, project_dir)
                if code != 0 and is_cache_fetch(cmd):
                    print(f"warning: `{' '.join(cmd)}` failed with exit status {code}; no prebuilt .oleans "
                          "registered, `lake build` will compile Verity locally", file=sys.stderr)
                elif code != 0:
                    raise InitError(f"`{' '.join(cmd)}` failed with exit status {code}")
            installed = True
    print(next_steps(s, installed))
    return 0


def main(argv: list[str] | None = None) -> int:
    try:
        return run(argv)
    except InitError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
