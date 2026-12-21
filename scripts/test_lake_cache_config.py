#!/usr/bin/env python3
"""Unit tests for Lake R2 cache config, CI gating, and verity-import-check (#3042)."""

from __future__ import annotations

import functools
import http.server
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import tomllib
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lake_cache_evmyul_mappings import (
    CACHE_MAP_SCHEMA_VERSION,
    CACHE_OUTPUT_SCHEMA_VERSION,
    DEP_SCOPE_PREFIX,
    cache_namespace,
    classify_workspace,
    parse_cache_map_jsonl,
    emit_all_package_mappings,
    fetch_dependency_caches,
    fetch_workspace_cache,
    filter_unpublished,
    has_reservoir_dependencies,
    iter_manifest_packages,
    plan_root_fetches,
    read_manifest_rev,
    write_cache_map_jsonl,
)

ROOT = Path(__file__).resolve().parents[1]
LAKE_CACHE_TOML = ROOT / "lake-cache.toml"
VERIFY_YML = ROOT / ".github" / "workflows" / "verify.yml"
LAKE_R2_CACHE_YML = ROOT / ".github" / "workflows" / "lake-r2-cache.yml"
CORE_MANIFEST = ROOT / "packages" / "verity-core" / "lake-manifest.json"
IMPORTER_CLI_YML = ROOT / ".github" / "workflows" / "importer-cli-cache.yml"
IMPORTER_CLI_BUILD_YML = ROOT / ".github" / "workflows" / "importer-cli-build.yml"
LAKE_MANIFEST = ROOT / "lake-manifest.json"
IMPORT_CHECK_BIN = ROOT / ".lake" / "build" / "bin" / "verity-import-check"
SOLC_0834 = ROOT / ".lake" / "solidity-import" / "solc-0.8.34"


class _SilentHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:  # noqa: A002
        pass


def _git_pkg(name: str, scope: str = "", subdir: str | None = None) -> dict:
    return {
        "type": "git",
        "name": name,
        "scope": scope,
        "url": f"https://example.invalid/{name}.git",
        "rev": "0" * 40,
        "inputRev": "main",
        "subDir": subdir,
        "inherited": False,
        "manifestFile": "lake-manifest.json",
        "configFile": "lakefile.lean",
    }


class LakeCacheConfigTests(unittest.TestCase):
    def test_lake_cache_toml_schema_and_public_r2_endpoints(self) -> None:
        self.assertTrue(LAKE_CACHE_TOML.is_file(), "lake-cache.toml must exist at repo root")
        data = tomllib.loads(LAKE_CACHE_TOML.read_text(encoding="utf-8"))
        cache = data.get("cache", {})
        self.assertEqual(cache.get("defaultService"), "verity")
        self.assertNotIn("defaultUploadService", cache)
        services = cache.get("service", [])
        self.assertIsInstance(services, list)
        verity_services = [s for s in services if s.get("name") == "verity"]
        self.assertEqual(len(verity_services), 1)
        svc = verity_services[0]
        self.assertEqual(svc.get("kind"), "s3")
        self.assertEqual(svc.get("artifactEndpoint"), "https://verity.lfg.rs/a0")
        self.assertEqual(svc.get("revisionEndpoint"), "https://verity.lfg.rs/r0")
        self.assertNotIn("key", svc)

    def test_verify_yml_never_sees_r2_write_secrets(self) -> None:
        # PR CI (verify.yml) must never reference the R2 write key: publishing lives in
        # the separate main-only, daily lake-r2-cache.yml workflow (0 s added to PR CI).
        text = VERIFY_YML.read_text(encoding="utf-8")
        without_comments = "\n".join(
            line for line in text.splitlines() if not line.lstrip().startswith("#")
        )
        self.assertNotIn("LAKE_CACHE_KEY", without_comments)
        self.assertNotIn("LAKE_CACHE_S3_ENDPOINT", without_comments)
        self.assertNotIn("lake cache put", without_comments)

    def test_lake_r2_cache_workflow_is_main_only_and_scoped(self) -> None:
        self.assertTrue(LAKE_R2_CACHE_YML.is_file(), "lake-r2-cache.yml must exist")
        text = LAKE_R2_CACHE_YML.read_text(encoding="utf-8")

        # Never on pull requests or merges: only called by the daily snapshot release or
        # dispatched by hand; never cancelled mid-upload.
        triggers = re.search(r"(?m)^on:\n(?P<body>(?:(?: .*)?\n)+)", text)
        self.assertIsNotNone(triggers)
        self.assertEqual(
            re.findall(r"(?m)^  (\w+):", triggers.group("body")), ["workflow_call", "workflow_dispatch"]
        )
        self.assertIn("cancel-in-progress: false", text)
        self.assertRegex(text, r"(?m)^permissions:\n  contents: read")
        self.assertIn(
            "if: github.repository == 'lfglabs-dev/verity' && github.ref == 'refs/heads/main'", text
        )
        # Builds and checks the requested commit, which need not be the run's GITHUB_SHA.
        self.assertIn("          ref: ${{ inputs.ref }}\n", text)
        self.assertNotIn("${GITHUB_SHA}", text)

        # The write key is only visible to the single upload step, which fails without it.
        self.assertEqual(text.count("secrets.LAKE_CACHE_KEY"), 1)
        self.assertEqual(text.count("secrets.LAKE_CACHE_S3_ENDPOINT"), 1)
        upload = re.search(
            r"      - name: Upload mappings and artifacts to R2\n(?P<body>(?:        .*\n|\n)+)", text
        )
        self.assertIsNotNone(upload, "Missing R2 upload step")
        body = upload.group("body")
        self.assertIn("secrets.LAKE_CACHE_KEY", body)
        self.assertIn('if [ -z "${LAKE_CACHE_KEY:-}" ] || [ -z "${LAKE_CACHE_S3_ENDPOINT:-}" ]', body)
        self.assertRegex(body, r"secret not configured\.\"\n +exit 1\n")
        self.assertIn('LAKE_CACHE_ARTIFACT_ENDPOINT="${endpoint}/a0"', body)
        self.assertIn('LAKE_CACHE_REVISION_ENDPOINT="${endpoint}/r0"', body)

        # All three scopes are published; Lake 4.36 `cache put` rejects `--rev`.
        self.assertIn('--scope="lfglabs-dev/verity/${TOOLCHAIN_TAG}"', body)
        self.assertIn('--scope="lfglabs-dev/verity-core/${TOOLCHAIN_TAG}"', body)
        self.assertIn('--scope="lfglabs-dev/verity-deps/${pkg}/${TOOLCHAIN_TAG}"', body)
        self.assertIn('--package "${pkg}"', body)
        self.assertNotRegex(body, r"--rev[= ]")
        # Dependencies before root maps, so a published root map always finds them.
        self.assertLess(body.index("verity-deps"), body.index('lfglabs-dev/verity/${TOOLCHAIN_TAG}'))

        # Plain Lake build with output mappings, incremental from the nearest published ancestor.
        self.assertIn('LAKE_ARTIFACT_CACHE: "true"', text)
        self.assertIn('LAKE_RESTORE_ARTIFACTS: "true"', text)
        self.assertIn("python3 scripts/lake_cache_evmyul_mappings.py --fetch --mappings-only\n", text)
        self.assertIn("--fetch --mappings-only --repo-root packages/verity-core", text)
        self.assertIn('lake build -o "${RUNNER_TEMP}/verity-outputs.jsonl"', text)
        self.assertIn('cd packages/verity-core && lake build -o "${RUNNER_TEMP}/verity-core-outputs.jsonl"', text)
        self.assertIn("--only-unpublished", text)
        self.assertIn("git diff --exit-code -- lake-manifest.json", text)

        # An unreadable published map fails the job (and so the release that calls it).
        check = text[text.index("- name: Verify the published maps are publicly readable"):]
        self.assertIn('sha="$(git rev-parse HEAD)"', check)
        self.assertRegex(check, r"::error::Published map is not publicly readable.*\n +exit 1\n")

    def test_importer_cli_workflow_triggers_and_permissions(self) -> None:
        self.assertTrue(IMPORTER_CLI_YML.is_file(), "importer-cli-cache.yml must exist")
        self.assertTrue(IMPORTER_CLI_BUILD_YML.is_file(), "importer-cli-build.yml must exist")
        text = IMPORTER_CLI_YML.read_text(encoding="utf-8")
        build_text = IMPORTER_CLI_BUILD_YML.read_text(encoding="utf-8")

        # Must NEVER trigger on pull_request (0s added to PR CI)
        self.assertNotRegex(text, r"(?m)^  pull_request:")
        self.assertRegex(text, r"(?m)^  push:\n    branches: \[main\]")
        self.assertRegex(text, r"(?m)^  workflow_dispatch:")

        # Required path filters
        for path_glob in (
            "Compiler/SolidityImport/**",
            "Compiler/CompilationModel/**",
            "Compiler/ImportCheckMain.lean",
            "lean-toolchain",
            "lakefile.lean",
            "lake-cache.toml",
            "scripts/lake_cache_evmyul_mappings.py",
            ".github/workflows/importer-cli-cache.yml",
            ".github/workflows/importer-cli-build.yml",
        ):
            self.assertIn(f"'{path_glob}'", text)

        # Least-privilege top-level permissions; contents: write only in publish job
        self.assertRegex(text, r"(?m)^permissions:\n  contents: read")
        self.assertIn("cache-main", text)
        self.assertIn("SHA256SUMS.txt", text)
        # The build matrix is the shared reusable workflow (also used by
        # snapshot-release.yml); it is call-only and read-only.
        self.assertIn("uses: ./.github/workflows/importer-cli-build.yml", text)
        self.assertRegex(build_text, r"(?m)^on:\n  workflow_call:")
        self.assertNotRegex(build_text, r"(?m)^  (push|pull_request|pull_request_target|schedule):")
        self.assertRegex(build_text, r"(?m)^permissions:\n  contents: read")
        self.assertNotIn("contents: write", build_text)
        self.assertIn("target: linux-x86_64", build_text)
        self.assertIn("target: darwin-arm64", build_text)
        # The embedded SHA is the commit actually checked out (inputs.ref or GITHUB_SHA).
        self.assertIn("ref: ${{ inputs.ref }}", build_text)
        self.assertIn('BUILD_SHA="$(git rev-parse HEAD)"', build_text)
        self.assertIn('os.environ["BUILD_SHA"]', build_text)
        # Bootstrap step fetches verity + dependency mappings (evmyul, mathlib, etc.)
        self.assertIn("python3 scripts/lake_cache_evmyul_mappings.py --fetch --mappings-only", build_text)
        # On-demand --mappings-only build must keep LAKE_CONFIG=./lake-cache.toml set
        self.assertIn("export LAKE_CONFIG=./lake-cache.toml", build_text)
        # Publish job runs without checkout so it must set GH_REPO and gate dispatch to main
        self.assertIn("GH_REPO: ${{ github.repository }}", text)
        self.assertIn(
            "if: (github.event_name == 'push' || github.event_name == 'workflow_dispatch') && github.ref == 'refs/heads/main'",
            text,
        )

    def test_namespace_rejects_mismatches_and_separates_inputs(self) -> None:
        version = f"Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit {'a' * 40}, Release)"
        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.check_output") as lean:
            root = Path(tmp)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.37.1")
            manifest = root / "lake-manifest.json"
            manifest.write_text("{}")
            lakefile = root / "lakefile.lean"
            lakefile.write_text("package verity")
            lean.return_value = version
            stable = cache_namespace(root)
            self.assertEqual(stable, cache_namespace(root))
            for other in ("4.36.0", "4.38.0-rc1"):
                lean.return_value = version.replace("4.37.1", other)
                with self.assertRaises(ValueError):
                    cache_namespace(root)
            for before, after in (("x86_64", "aarch64"), ("a" * 40, "b" * 40)):
                lean.return_value = version.replace(before, after)
                self.assertNotEqual(stable, cache_namespace(root))
            lean.return_value = version
            with patch.dict(os.environ, {"LEAN_CFLAGS": "-O0"}):
                self.assertNotEqual(stable, cache_namespace(root))
            manifest.write_text('{"packages":[]}')
            self.assertNotEqual(stable, cache_namespace(root))
            manifest.write_text("{}")
            lakefile.write_text("package verity where")
            self.assertNotEqual(stable, cache_namespace(root))

    def test_invalid_maps_are_rejected(self) -> None:
        with self.assertRaises(ValueError):
            parse_cache_map_jsonl('"2026-03-16"')
        for bad in [True, -1, 2**64, "invalid", "abc", []]:
            with self.assertRaises(ValueError):
                parse_cache_map_jsonl(json.dumps(CACHE_MAP_SCHEMA_VERSION) + "\n" + json.dumps([bad, {}]))

    def test_dependency_mappings_packaging_and_r2_fetch(self) -> None:
        pkgs = dict(iter_manifest_packages(LAKE_MANIFEST))
        self.assertIn("evmyul", pkgs)
        self.assertIn("mathlib", pkgs)
        self.assertEqual(len(read_manifest_rev(LAKE_MANIFEST, "evmyul")), 40)
        self.assertEqual(len(read_manifest_rev(LAKE_MANIFEST, "mathlib")), 40)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            src_cache = tmp_path / "src_cache"
            for pkg_name, input_hash, art_hash in (
                ("evmyul", "0121d37612f326d0", "3a655adcee611dee"),
                ("mathlib", "fedcba9876543210", "8f9f98591a957375"),
            ):
                outputs_dir = src_cache / "outputs" / pkg_name
                outputs_dir.mkdir(parents=True)
                (outputs_dir / f"{input_hash}.json").write_text(
                    json.dumps(
                        {
                            "service": None,
                            "schemaVersion": CACHE_OUTPUT_SCHEMA_VERSION,
                            "data": {"o": [f"{art_hash}.olean"], "m": False},
                        }
                    ),
                    encoding="utf-8",
                )

            out_dir = tmp_path / "emitted"
            emitted = emit_all_package_mappings(src_cache, out_dir, LAKE_MANIFEST)
            emitted_names = {name for name, _, _, _ in emitted}
            self.assertEqual(emitted_names, {"evmyul", "mathlib"})

            # Serve the emitted JSONL maps + artifacts on a local mock R2 HTTP server
            r2_root = tmp_path / "r2"
            toolchain_tag = "v4.37.1"
            for name, rev, jsonl_path, _ in emitted:
                rev_dest = r2_root / "r0" / DEP_SCOPE_PREFIX / name / toolchain_tag / f"{rev}.jsonl"
                rev_dest.parent.mkdir(parents=True, exist_ok=True)
                rev_dest.write_bytes(jsonl_path.read_bytes())

            for name, art_hash in (("evmyul", "3a655adcee611dee"), ("mathlib", "8f9f98591a957375")):
                art_dest = r2_root / "a0" / DEP_SCOPE_PREFIX / name / toolchain_tag / f"{art_hash}.art"
                art_dest.parent.mkdir(parents=True, exist_ok=True)
                art_dest.write_bytes(f"olean-{name}".encode("utf-8"))

            handler = functools.partial(_SilentHandler, directory=str(r2_root))
            server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
            port = server.server_address[1]
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                mock_cfg = tmp_path / "lake-cache.toml"
                mock_cfg.write_text(
                    f'[cache]\ndefaultService = "verity"\n\n'
                    f'[[cache.service]]\nname = "verity"\nkind = "s3"\n'
                    f'artifactEndpoint = "http://127.0.0.1:{port}/a0"\n'
                    f'revisionEndpoint = "http://127.0.0.1:{port}/r0"\n',
                    encoding="utf-8",
                )
                # 1. Always verify mappings-only registration (works on runners without `lake`)
                map_only_cache = tmp_path / "map_only_cache"
                for wrong_tag in ("v4.36.0", "v4.38.0-rc1"):
                    self.assertEqual(
                        fetch_dependency_caches(map_only_cache, LAKE_MANIFEST, mock_cfg, wrong_tag), {}
                    )
                    self.assertFalse(map_only_cache.exists())
                counts = fetch_dependency_caches(
                    cache_dir=map_only_cache,
                    manifest_path=LAKE_MANIFEST,
                    lake_config_path=mock_cfg,
                    toolchain_tag=toolchain_tag,
                    mappings_only=True,
                )
                self.assertEqual(counts, {"evmyul": 1, "mathlib": 1})
                evmyul_out = json.loads(
                    (map_only_cache / "outputs" / "evmyul" / "0121d37612f326d0.json").read_text("utf-8")
                )
                self.assertEqual(evmyul_out["service"], "verity")
                self.assertEqual(evmyul_out["scope"], f"{DEP_SCOPE_PREFIX}/evmyul/{toolchain_tag}")

                # 2. When `lake` is installed, verify eager hash-checked download AND tamper rejection
                if shutil.which("lake"):
                    dst_cache = tmp_path / "dst_cache"
                    eager_counts = fetch_dependency_caches(
                        cache_dir=dst_cache,
                        manifest_path=LAKE_MANIFEST,
                        lake_config_path=mock_cfg,
                        toolchain_tag=toolchain_tag,
                        mappings_only=False,
                    )
                    self.assertEqual(eager_counts, {"evmyul": 1, "mathlib": 1})
                    self.assertEqual(
                        (dst_cache / "artifacts" / "3a655adcee611dee.olean").read_bytes(),
                        b"olean-evmyul",
                    )
                    self.assertEqual(
                        (dst_cache / "artifacts" / "8f9f98591a957375.olean").read_bytes(),
                        b"olean-mathlib",
                    )

                    # Tamper with artifact bytes and confirm Lake rejects hash mismatch without poisoning cache
                    tampered_art = (
                        r2_root / "a0" / DEP_SCOPE_PREFIX / "evmyul" / toolchain_tag / "3a655adcee611dee.art"
                    )
                    tampered_art.write_bytes(b"corrupted-olean-bytes")
                    bad_cache = tmp_path / "bad_cache"
                    with self.assertRaises(RuntimeError):
                        fetch_dependency_caches(
                            cache_dir=bad_cache,
                            manifest_path=LAKE_MANIFEST,
                            lake_config_path=mock_cfg,
                            toolchain_tag=toolchain_tag,
                            mappings_only=False,
                        )
                    self.assertFalse((bad_cache / "artifacts" / "3a655adcee611dee.olean").exists())
            finally:
                server.shutdown()
                server.server_close()

    def test_workspace_classification_root_core_and_consumers(self) -> None:
        self.assertEqual(classify_workspace(LAKE_MANIFEST), ("verity", []))
        self.assertEqual(classify_workspace(CORE_MANIFEST), ("verity-core", []))
        self.assertTrue(has_reservoir_dependencies(LAKE_MANIFEST))
        self.assertFalse(has_reservoir_dependencies(CORE_MANIFEST))
        self.assertEqual(
            plan_root_fetches(LAKE_MANIFEST, "v4.36.0"), [(None, "lfglabs-dev/verity/v4.36.0")]
        )
        self.assertEqual(
            plan_root_fetches(CORE_MANIFEST, "v4.36.0"), [(None, "lfglabs-dev/verity-core/v4.36.0")]
        )
        with tempfile.TemporaryDirectory() as tmp:
            manifest = Path(tmp) / "lake-manifest.json"
            for packages, expected in (
                ([_git_pkg("«verity-core»", subdir="packages/verity-core")], ["verity-core"]),
                ([_git_pkg("verity"), _git_pkg("mathlib")], ["verity"]),
                ([_git_pkg("verity"), _git_pkg("verity-core", subdir="packages/verity-core")], ["verity", "verity-core"]),
                ([_git_pkg("mathlib")], []),
            ):
                manifest.write_text(
                    json.dumps({"version": "1.1.0", "name": "client", "packages": packages}),
                    encoding="utf-8",
                )
                root, consumed = classify_workspace(manifest)
                self.assertIsNone(root)
                self.assertEqual(consumed, expected)
                # A consumer is never looked up by its own revisions, only via `--package`.
                self.assertEqual(
                    plan_root_fetches(manifest, "v4.36.0"),
                    [(name, f"lfglabs-dev/{name}/v4.36.0") for name in expected],
                )

    def test_fetch_commands_for_consumers_and_empty_dependency_graphs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            bin_dir = tmp_path / "bin"
            bin_dir.mkdir()
            log = tmp_path / "lake.log"
            fake_lake = bin_dir / "lake"
            fake_lake.write_text(
                "#!/usr/bin/env python3\nimport json, os, sys\n"
                f"open({str(log)!r}, 'a').write(json.dumps([sys.argv[1:], os.environ.get('LAKE_CONFIG')]) + '\\n')\n",
                encoding="utf-8",
            )
            fake_lake.chmod(0o755)

            counter = iter(range(1000))

            def run(packages: list[dict], name: str) -> list[tuple[list[str], str | None]]:
                ws = tmp_path / f"ws-{name}-{next(counter)}"
                ws.mkdir()
                (ws / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
                (ws / "lake-manifest.json").write_text(
                    json.dumps({"version": "1.1.0", "name": name, "packages": packages}), encoding="utf-8"
                )
                log.write_text("", encoding="utf-8")
                env_patch = {
                    "PATH": f"{bin_dir}{os.pathsep}{os.environ.get('PATH', '')}",
                    "LAKE_CACHE_DIR": str(ws / "cache"),
                }
                old = {k: os.environ.get(k) for k in env_patch}
                os.environ.update(env_patch)
                try:
                    # Unreachable revision endpoint: dependency lookups just miss.
                    cfg = ws / "lake-cache.toml"
                    cfg.write_text(
                        '[cache]\ndefaultService = "verity"\n\n[[cache.service]]\nname = "verity"\n'
                        'kind = "s3"\nartifactEndpoint = "http://127.0.0.1:9/a0"\n'
                        'revisionEndpoint = "http://127.0.0.1:9/r0"\n',
                        encoding="utf-8",
                    )
                    fetch_workspace_cache(ws, mappings_only=True)
                finally:
                    for k, v in old.items():
                        if v is None:
                            os.environ.pop(k, None)
                        else:
                            os.environ[k] = v
                return [tuple(json.loads(line)) for line in log.read_text(encoding="utf-8").splitlines()]

            # verity-core consumer: empty Reservoir graph -> no Reservoir call, no root
            # backtracking against the consumer's history; verity-core by Verity revision.
            calls = run([_git_pkg("verity-core", subdir="packages/verity-core")], "client")
            self.assertEqual(len(calls), 1, calls)
            args, lake_config = calls[0]
            self.assertEqual(
                args,
                ["cache", "get", "--scope=lfglabs-dev/verity-core/v4.36.0", "--package=verity-core", "--mappings-only"],
            )
            self.assertTrue(lake_config and lake_config.endswith("lake-cache.toml"))

            # Full-verity consumer with Reservoir-scoped transitive deps.
            calls = run(
                [_git_pkg("verity"), _git_pkg("batteries", scope="leanprover-community")], "client"
            )
            self.assertEqual(calls[0], (["cache", "get", "--max-revs=1", "--mappings-only"], None))
            self.assertEqual(
                calls[1][0],
                ["cache", "get", "--scope=lfglabs-dev/verity/v4.36.0", "--package=verity", "--mappings-only"],
            )
            self.assertEqual(len(calls), 2, calls)

            # packages/verity-core as the workspace root: own scope, no `--package`, no Reservoir.
            calls = run([], "«verity-core»")
            self.assertEqual(
                [c[0] for c in calls],
                [["cache", "get", "--scope=lfglabs-dev/verity-core/v4.36.0", "--mappings-only"]],
            )

            # Unrelated project: nothing to fetch, no lake invocation at all.
            self.assertEqual(run([_git_pkg("mathlib")], "client"), [])

    def test_only_unpublished_dependency_maps_are_uploaded(self) -> None:
        rows = [
            ("evmyul", "a" * 40, Path("evmyul-outputs.jsonl"), 3),
            ("mathlib", "b" * 40, Path("mathlib-outputs.jsonl"), 9),
        ]
        seen: list[str] = []

        def exists(url: str) -> bool:
            seen.append(url)
            return "/mathlib/" in url

        kept = filter_unpublished(rows, LAKE_CACHE_TOML, "v4.36.0", exists=exists)
        self.assertEqual([r[0] for r in kept], ["evmyul"])
        self.assertIn(
            f"https://verity.lfg.rs/r0/{DEP_SCOPE_PREFIX}/mathlib/v4.36.0/{'b' * 40}.jsonl", seen
        )

    def test_verity_import_check_cli_end_to_end_and_staleness_warning(self) -> None:
        if not IMPORT_CHECK_BIN.is_file() or not SOLC_0834.is_file():
            self.skipTest("verity-import-check binary or pinned solc not present in this environment")

        ver_proc = subprocess.run(
            [str(IMPORT_CHECK_BIN), "--version"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(ver_proc.returncode, 0, ver_proc.stderr)
        self.assertTrue(ver_proc.stdout.strip().startswith("verity-import-check "))

        env = os.environ.copy()
        env["VERITY_IMPORT_CHECK_BUILD_SHA"] = "0000000000000000000000000000000000000000"
        survey_proc = subprocess.run(
            [
                str(IMPORT_CHECK_BIN),
                str(ROOT / "Contracts" / "SolidityImportSmoke" / "AbiCanonicality.sol"),
                "--json",
            ],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertNotIn("PANIC", survey_proc.stderr)
        self.assertEqual(survey_proc.returncode, 0, survey_proc.stderr + survey_proc.stdout)
        self.assertIn("warning: verity-import-check", survey_proc.stderr)
        payload = json.loads(survey_proc.stdout)
        self.assertTrue(payload["allSupported"])
        self.assertGreaterEqual(len(payload["results"]), 1)
        self.assertEqual(payload["results"][0]["status"], "supported")

        # Foundry project directory auto-discovery AND single-.sol upward project root inference
        for target_rel in (
            Path("Contracts/SolidityImportSmoke/inferred-remappings"),
            Path("Contracts/SolidityImportSmoke/inferred-remappings/src/Entry.sol"),
        ):
            foundry_proc = subprocess.run(
                [str(IMPORT_CHECK_BIN), str(ROOT / target_rel), "--json"],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotIn("PANIC", foundry_proc.stderr)
            self.assertEqual(foundry_proc.returncode, 0, foundry_proc.stderr + foundry_proc.stdout)
            foundry_payload = json.loads(foundry_proc.stdout)
            self.assertTrue(foundry_payload["allSupported"])
            self.assertGreaterEqual(len(foundry_payload["results"]), 1)

        # Unsupported survey reports per-root unsupported constructs and exits 1
        unsup_proc = subprocess.run(
            [
                str(IMPORT_CHECK_BIN),
                str(ROOT / "Contracts" / "SolidityImportSmoke" / "CollectUnsupportedSurvey.sol"),
                "--json",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertNotIn("PANIC", unsup_proc.stderr)
        self.assertEqual(unsup_proc.returncode, 1, unsup_proc.stderr + unsup_proc.stdout)
        unsup_payload = json.loads(unsup_proc.stdout)
        self.assertFalse(unsup_payload["allSupported"])
        self.assertEqual(unsup_payload["results"][0]["status"], "unsupported")
        self.assertEqual(unsup_payload["results"][0]["supportedRoots"], 1)
        self.assertEqual(unsup_payload["results"][0]["unsupportedRoots"], 2)

        # Overloaded functions in CollectUnsupportedRootBoundary.sol partition cleanly without name collision
        overload_proc = subprocess.run(
            [
                str(IMPORT_CHECK_BIN),
                str(ROOT / "Contracts" / "SolidityImportSmoke" / "CollectUnsupportedRootBoundary.sol"),
                "--json",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        overload_payload = json.loads(overload_proc.stdout)
        self.assertNotEqual(overload_payload["results"][0]["status"], "error")
        self.assertNotIn("root function name collision", json.dumps(overload_payload))

        # Inherited base functions, public state-variable getters, supported overloads, and remappings.txt comments
        with tempfile.TemporaryDirectory() as tmp:
            proj = Path(tmp) / "foundry-proj"
            (proj / "src").mkdir(parents=True)
            (proj / "lib" / "pkg" / "src").mkdir(parents=True)
            (proj / "remappings.txt").write_text(
                "# comment with foo=bar\n// slash comment baz=qux\npkg/=lib/pkg/src/\n",
                encoding="utf-8",
            )
            (proj / "lib" / "pkg" / "src" / "Base.sol").write_text(
                "pragma solidity 0.8.34;\n"
                "abstract contract GoodBase {\n"
                "    uint256 public total;\n"
                "    mapping(address => uint256) public balances;\n"
                "    function bump(uint256 x) external {\n"
                "        total = total + x;\n"
                "    }\n"
                "    function bump(uint256 x, uint256 y) external {\n"
                "        total = total + x + y;\n"
                "    }\n"
                "}\n"
                "abstract contract BadBase {\n"
                "    function badLoop() external pure returns (uint256) {\n"
                "        uint256 x = 0;\n"
                "        do { x++; } while (x < 1);\n"
                "        return x;\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            good_sol = proj / "src" / "GoodChild.sol"
            good_sol.write_text(
                "pragma solidity 0.8.34;\n"
                'import "pkg/Base.sol";\n'
                "contract GoodChild is GoodBase {}\n",
                encoding="utf-8",
            )
            bad_sol = proj / "src" / "BadChild.sol"
            bad_sol.write_text(
                "pragma solidity 0.8.34;\n"
                'import "pkg/Base.sol";\n'
                "contract BadChild is BadBase {\n"
                "    function version() external pure returns (uint256) { return 1; }\n"
                "}\n",
                encoding="utf-8",
            )

            good_res = subprocess.run(
                [str(IMPORT_CHECK_BIN), str(good_sol), "--json"],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(good_res.returncode, 0, good_res.stderr + good_res.stdout)
            good_json = json.loads(good_res.stdout)
            self.assertTrue(good_json["allSupported"])
            self.assertEqual(good_json["results"][0]["supportedRoots"], 4)

            bad_res = subprocess.run(
                [str(IMPORT_CHECK_BIN), str(bad_sol), "--json"],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(bad_res.returncode, 1, bad_res.stderr + bad_res.stdout)
            bad_json = json.loads(bad_res.stdout)
            self.assertFalse(bad_json["allSupported"])
            self.assertEqual(bad_json["results"][0]["status"], "unsupported")
            self.assertEqual(bad_json["results"][0]["supportedRoots"], 1)
            self.assertEqual(bad_json["results"][0]["unsupportedRoots"], 1)

            # Multi-token parameter types (`address payable[]`, external function pointers) must not truncate or abort
            multi_tok_sol = proj / "src" / "MultiTokenParams.sol"
            multi_tok_sol.write_text(
                "pragma solidity 0.8.34;\n"
                "contract MultiTokenParams {\n"
                "    function ok() external pure returns (uint256) { return 42; }\n"
                "    function payMany(address payable[] calldata recips) external pure returns (uint256) {\n"
                "        return recips.length;\n"
                "    }\n"
                "    function applyFn(\n"
                "        function(uint256, uint256) external pure returns (uint256) f,\n"
                "        address payable[] calldata recips\n"
                "    ) external pure returns (uint256) {\n"
                "        return f(1, recips.length);\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            multi_res = subprocess.run(
                [str(IMPORT_CHECK_BIN), str(multi_tok_sol), "--json"],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            multi_json = json.loads(multi_res.stdout)
            self.assertNotEqual(multi_json["results"][0]["status"], "error", multi_res.stdout)
            self.assertGreaterEqual(multi_json["results"][0]["supportedRoots"], 1)

            # Explicit --function with nested parentheses in function-pointer parameter type parses cleanly
            explicit_fn_res = subprocess.run(
                [
                    str(IMPORT_CHECK_BIN),
                    str(multi_tok_sol),
                    "--contract",
                    "MultiTokenParams",
                    "--function",
                    "applyFn(function (uint256,uint256) pure external returns (uint256),address payable[])",
                    "--json",
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            explicit_fn_json = json.loads(explicit_fn_res.stdout)
            self.assertNotEqual(explicit_fn_json["results"][0]["status"], "error", explicit_fn_res.stdout)

            # Cold checkout without `.lake/build` .oleans works standalone (cache-main / --mappings-only cold start)
            cold_root = Path(tmp) / "cold-verity-root"
            cold_root.mkdir(parents=True)
            (cold_root / "lakefile.lean").write_bytes((ROOT / "lakefile.lean").read_bytes())
            (cold_root / "Compiler").symlink_to(ROOT / "Compiler", target_is_directory=True)
            (cold_root / "Verity").symlink_to(ROOT / "Verity", target_is_directory=True)
            (cold_root / ".lake" / "solidity-import").mkdir(parents=True)
            (cold_root / ".lake" / "solidity-import" / "solc-0.8.34").symlink_to(SOLC_0834)
            self.assertFalse((cold_root / ".lake" / "build").exists())

            cold_res = subprocess.run(
                [
                    str(IMPORT_CHECK_BIN),
                    str(ROOT / "Contracts" / "SolidityImportSmoke" / "AbiCanonicality.sol"),
                    "--verity-root",
                    str(cold_root),
                    "--json",
                ],
                cwd=tmp,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotIn("PANIC", cold_res.stderr)
            self.assertEqual(cold_res.returncode, 0, cold_res.stderr + cold_res.stdout)
            cold_json = json.loads(cold_res.stdout)
            self.assertTrue(cold_json["allSupported"])

            # Invalid --verity-root in --json mode exits 2 with structured JSON error
            bad_root_res = subprocess.run(
                [
                    str(IMPORT_CHECK_BIN),
                    str(good_sol),
                    "--verity-root",
                    str(Path(tmp) / "missing-verity-root"),
                    "--json",
                ],
                cwd=tmp,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(bad_root_res.returncode, 2, bad_root_res.stderr + bad_root_res.stdout)
            bad_root_json = json.loads(bad_root_res.stdout)
            self.assertIn("error", bad_root_json)
            self.assertFalse(bad_root_json["allSupported"])

            # Removed --remapping flag is rejected with exit 2 (parity with importSlice)
            remap_flag_res = subprocess.run(
                [
                    str(IMPORT_CHECK_BIN),
                    str(good_sol),
                    "--remapping",
                    "pkg/=other/",
                    "--json",
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(remap_flag_res.returncode, 2)

    def test_import_check_main_has_zero_unsafe_declarations(self) -> None:
        src = (ROOT / "Compiler" / "ImportCheckMain.lean").read_text(encoding="utf-8")
        self.assertNotRegex(src, r"\bunsafe\b")
        self.assertNotIn("implemented_by", src)
        self.assertNotIn("enableInitializersExecution", src)


if __name__ == "__main__":
    unittest.main()
