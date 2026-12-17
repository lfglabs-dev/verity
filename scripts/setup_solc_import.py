#!/usr/bin/env python3
"""Install pinned solc releases for the Solidity importer (`solidity_import`).

The binaries are written to `.lake/solidity-import/solc-<version>`.
Lake elaboration never downloads the compiler.
"""

from __future__ import annotations

import argparse
import hashlib
import platform
import shutil
import sys
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RELEASES = {
    "0.7.6": {
        "binary_name": "solc-0.7.6",
        "long_version": "0.7.6+commit.7338295f",
        "sha256": {
            "linux-amd64": "bd69ea85427bf2f4da74cb426ad951dd78db9dfdd01d791208eccc2d4958a6bb",
            "macosx-amd64": "a6a8f9f9388c5fcd9222474e00270242c832e936b0f5257c20374d27ee5bd1ab",
        },
    },
    "0.8.39": {
        "binary_name": "solc-0.8.39",
        "long_version": "0.8.39+commit.ce47f2c8",
        "sha256": {
            "linux-amd64": "b8b0642d46838575d3177628b685564b52f51f2aee546cb4dce781951d23c666",
            "macosx-amd64": "6134d77c433e3b714b64b4101a6147cacff93d50137c0b66ab80825fb274ef51",
        },
    },
    "0.8.38": {
        "binary_name": "solc-0.8.38",
        "long_version": "0.8.38+commit.1835d247",
        "sha256": {
            "linux-amd64": "65c3180a336eabb6bdc4bbd49cc405aeb233976964ae6c11fba2a6c8be8f3243",
            "macosx-amd64": "b18ac1d1f48394c71ca9aefbf0fb94fef24c87b358f48578de5941e234e0a2a9",
        },
    },
    "0.8.35": {
        "binary_name": "solc-0.8.35",
        "long_version": "0.8.35+commit.47b9dedd",
        "sha256": {
            "linux-amd64": "fa8ac9a32d301ad023a36ee5a29f8e291fe3200c60244e43c142539e82a617f4",
            "macosx-amd64": "6e432580d973cae74c869ef4f737529e73fec5b200dce3c08d5e76c4a6b19159",
        },
    },
    "0.8.34": {
        "binary_name": "solc-0.8.34",
        "long_version": "0.8.34+commit.80d5c536",
        "sha256": {
            "linux-amd64": "d40adc6f9fdbb22a97d32a02fa05688bf2ee7886affc48c9851b0afd4a726b39",
            "macosx-amd64": "0a2829292697dda542e4e365bb63fbd6d3ed51537140222a880ab760cffa7746",
        },
    },
    "0.8.33": {
        "binary_name": "solc-0.8.33",
        "long_version": "0.8.33+commit.64118f21",
        "sha256": {
            "linux-amd64": "1274e5c4621ae478090c5a1f48466fd3c5f658ed9e14b15a0b213dc806215468",
            "macosx-amd64": "8324280591ce398d7e2722846bc10ecf1779b13a328ef97b687c92cd9c70801a",
        },
    },
    "0.8.30": {
        "binary_name": "solc-0.8.30",
        "long_version": "0.8.30+commit.73712a01",
        "sha256": {
            "linux-amd64": "f3e987dc6ecebd4bd350c48edcbc320b46cf9e3109bd3fc3d88f1acaf4c428f7",
            "macosx-amd64": "738dcdc6afddeb505ee4e4ef24f1c1fdba2b8c924e614cbbf5801a5b062dd683",
        },
    },
    "0.8.28": {
        "binary_name": "solc-0.8.28",
        "long_version": "0.8.28+commit.7893614a",
        "sha256": {
            "linux-amd64": "9a0fb7e0db2c0641dbae1c5cc645dc686820c83af516226abb1c0a2f76636f25",
            "macosx-amd64": "81515b0e53deaa266d549545ccaac0a5a96e6d4e8201c77f673b2c710976d9ea",
        },
    },
    "0.8.26": {
        "binary_name": "solc-0.8.26",
        "long_version": "0.8.26+commit.8a97fa7a",
        "sha256": {
            "linux-amd64": "d5f23436f443edb85d8e76906d12f0a86ce0490e7663a9e608efeb7a93f149ef",
            "macosx-amd64": "0ff016aef2396b12d1fc65429d8ea6cf53c2ee4b041bb8925644615ee1c30ab9",
        },
    },
    "0.8.24": {
        "binary_name": "solc-0.8.24",
        "long_version": "0.8.24+commit.e11b9ed9",
        "sha256": {
            "linux-amd64": "fb03a29a517452b9f12bcf459ef37d0a543765bb3bbc911e70a87d6a37c30d5f",
            "macosx-amd64": "cc2d44c706905ccc382f484625dff61d741e0c24232d226f139a6835fc644f3f",
        },
    },
    "0.8.20": {
        "binary_name": "solc-0.8.20",
        "long_version": "0.8.20+commit.a1b79de6",
        "sha256": {
            "linux-amd64": "0479d44fdf9c501c25337fdc540419f1593b884a87b47f023da4f1c700fda782",
            "macosx-amd64": "fc329945e0068e4e955d0a7b583776dc8d25e72ab657a044618a7ce7dd0519aa",
        },
    },
    "0.8.19": {
        "binary_name": "solc-0.8.19",
        "long_version": "0.8.19+commit.7dd6d404",
        "sha256": {
            "linux-amd64": "7a5c1d3dc9a8eba62bb2ec37192c9178ae5fe8a54a56e5573fd3c9c17cd9eb48",
            "macosx-amd64": "38c8523ab67e0b3e21c48189d6bfb99ad6879b9ce02e0d802ec8be598bb2622d",
        },
    },
    "0.8.10": {
        "binary_name": "solc-0.8.10",
        "long_version": "0.8.10+commit.fc410830",
        "sha256": {
            "linux-amd64": "c7effacf28b9d64495f81b75228fbf4266ac0ec87e8f1adc489ddd8a4dd06d89",
            "macosx-amd64": "a79fff23aeb35be856e446827c44a9cfa4c382f29babd2f6a405ef73d1e2a4cc",
        },
    },
}


def host_platform() -> str:
    if sys.platform == "darwin":
        return "macosx-amd64"
    if sys.platform.startswith("linux") and platform.machine() in ("x86_64", "amd64"):
        return "linux-amd64"
    raise RuntimeError(f"no solc pin for {sys.platform} {platform.machine()}")


def file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def install(version: str, platform_name: str, dest: Path) -> None:
    release = RELEASES[version]
    long_version = release["long_version"]
    expected = release["sha256"][platform_name]
    cached = ROOT / ".lake" / "coverage" / "compilers" / release["binary_name"]
    if cached.exists() and file_sha256(cached) == expected:
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(cached, dest)
        dest.chmod(0o755)
        print(f"installed {long_version} ({platform_name}) at {dest} from local cache")
        return
    list_url = f"https://binaries.soliditylang.org/{platform_name}/list.json"
    request = urllib.request.Request(list_url, headers={"User-Agent": f"verity-official-solc/{version}"})
    import json
    with urllib.request.urlopen(request, timeout=60) as response:
        payload = json.load(response)
    match = None
    for entry in payload.get("builds", []):
        if entry.get("longVersion") == long_version:
            match = entry
            break
    if match is None:
        raise RuntimeError(f"list.json has no build for {long_version}")
    published = str(match["sha256"])
    if published.startswith("0x"):
        published = published[2:]
    if published != expected:
        raise RuntimeError(f"list.json SHA-256 {published} != pin {expected}")
    url = f"https://binaries.soliditylang.org/{platform_name}/{match['path']}"
    dest.parent.mkdir(parents=True, exist_ok=True)
    tmp = dest.with_name(dest.name + ".tmp")
    try:
        binary = urllib.request.Request(url, headers={"User-Agent": f"verity-official-solc/{version}"})
        with urllib.request.urlopen(binary, timeout=60) as response, tmp.open("wb") as handle:
            handle.write(response.read())
        got = file_sha256(tmp)
        if got != expected:
            raise RuntimeError(f"downloaded SHA-256 {got} != {expected}")
        tmp.replace(dest)
        dest.chmod(0o755)
    finally:
        if tmp.exists():
            tmp.unlink()
    print(f"installed {long_version} ({platform_name}) at {dest}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", choices=tuple(RELEASES), default=None, help="pinned solc release")
    parser.add_argument("--all", action="store_true", help="install all pinned solc releases into .lake/solidity-import/")
    parser.add_argument("--output", type=Path, help="destination binary path")
    args = parser.parse_args()
    platform_name = host_platform()
    if args.all or (args.version is None and args.output is None):
        if args.output is not None:
            raise RuntimeError("--output cannot be combined with --all")
        for version, release in RELEASES.items():
            dest = ROOT / ".lake" / "solidity-import" / release["binary_name"]
            if dest.exists() and file_sha256(dest) == release["sha256"][platform_name]:
                print(f"already installed at {dest}")
            else:
                install(version, platform_name, dest)
        return 0
    version = args.version or "0.8.34"
    release = RELEASES[version]
    dest = args.output or (ROOT / ".lake" / "solidity-import" / release["binary_name"])
    if dest.exists() and file_sha256(dest) == release["sha256"][platform_name]:
        print(f"already installed at {dest}")
        return 0
    install(version, platform_name, dest)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"error: {exc}", file=sys.stderr)
        raise SystemExit(1)
