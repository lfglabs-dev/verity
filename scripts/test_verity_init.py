#!/usr/bin/env python3
"""Tests for `scripts/verity_init.py` (`verity init` scaffold, #3131)."""

from __future__ import annotations

import io
import json
import sys
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import setup_solc_import  # noqa: E402
import verity_init as vi  # noqa: E402

SHA_MAIN = "a" * 40
SHA_REL = "b" * 40
TOOLCHAIN = "leanprover/lean4:v4.36.0"


def fake_fetch(responses: dict[str, bytes]):
    calls: list[str] = []

    def fetch(url: str) -> bytes | None:
        calls.append(url)
        return responses.get(url)

    fetch.calls = calls  # type: ignore[attr-defined]
    return fetch


def core_toolchain_url(rev: str) -> str:
    return f"https://raw.githubusercontent.com/lfglabs-dev/verity/{rev}/packages/verity-core/lean-toolchain"


def root_toolchain_url(rev: str) -> str:
    return f"https://raw.githubusercontent.com/lfglabs-dev/verity/{rev}/lean-toolchain"


def latest_payload(tag: str = "v2026.12.21", sha: str = SHA_REL, toolchain: str = TOOLCHAIN) -> bytes:
    return json.dumps({"tag": tag, "sha": sha, "toolchain": toolchain, "binaries": {}, "cache": {}}).encode()


def no_remote(repo: str, ref: str) -> str | None:
    return None


def main_remote(repo: str, ref: str) -> str | None:
    return SHA_MAIN if ref == "refs/heads/main" else None


class Runner:
    """Fake command runner. `lake update` materializes the pinned Verity's fetch
    script (consumer-aware unless `legacy_fetch`), as the real one would."""

    def __init__(self, legacy_fetch: bool = False) -> None:
        self.calls: list[tuple[list[str], Path]] = []
        self.legacy_fetch = legacy_fetch

    def __call__(self, cmd: list[str], cwd: Path) -> int:
        self.calls.append((cmd, cwd))
        if cmd == ["lake", "update"]:
            body = "def fetch_workspace_cache(): pass\n"
            if not self.legacy_fetch:
                body += vi.CONSUMER_FETCH_MARKER + "): pass\n"
            for pkg in ("verity", "verity-core"):
                script = cwd / ".lake" / "packages" / pkg / "scripts" / "lake_cache_evmyul_mappings.py"
                script.parent.mkdir(parents=True, exist_ok=True)
                script.write_text(body, encoding="utf-8")
        return 0


def run_quiet(argv: list[str], **kwargs) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        try:
            code = vi.run(argv, **kwargs)
        except vi.InitError as exc:
            err.write(f"error: {exc}\n")
            code = 1
    return code, out.getvalue(), err.getvalue()


FOUNDRY_TOML = """\
[profile.default]
src = "src"
out = "out"
libs = ["lib"]
solc_version = "0.8.24"
evm_version = "cancun"
via_ir = true
optimizer = true
optimizer_runs = 1000
bytecode_hash = "none"
"""


class SyncTests(unittest.TestCase):
    def test_solc_pins_match_setup_solc_import(self) -> None:
        expected = {k: v["long_version"] for k, v in setup_solc_import.RELEASES.items()}
        self.assertEqual(vi.SOLC_LONG_VERSIONS, expected)
        self.assertEqual(set(vi.SOLC_MAX_EVM), set(expected))
        self.assertIn(vi.DEFAULT_SOLC, expected)

    def test_lake_cache_fallback_matches_repo(self) -> None:
        self.assertEqual(vi.LAKE_CACHE_TOML_FALLBACK, (ROOT / "lake-cache.toml").read_text(encoding="utf-8"))

    def test_core_subdir_exists(self) -> None:
        self.assertTrue((ROOT / vi.CORE_SUBDIR / "lean-toolchain").is_file())


class DetectionTests(unittest.TestCase):
    def test_non_foundry_and_auto_mode(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            self.assertIsNone(vi.detect_foundry(Path(tmp)))
            self.assertEqual(vi.resolve_mode("auto", None), "native")
            self.assertEqual(vi.resolve_mode("import", None), "import")

    def test_foundry_profile(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "foundry.toml").write_text(FOUNDRY_TOML, encoding="utf-8")
            f = vi.detect_foundry(Path(tmp))
            assert f is not None
            self.assertEqual((f.solc, f.evm_version, f.via_ir, f.optimizer, f.optimizer_runs, f.bytecode_hash),
                             ("0.8.24", "cancun", True, True, 1000, "none"))
            self.assertEqual(vi.resolve_mode("auto", f), "import")
            self.assertEqual(vi.resolve_mode("native", f), "native")

    def test_foundry_legacy_default_section_and_defaults(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "foundry.toml").write_text('[default]\nsrc = "contracts"\n', encoding="utf-8")
            f = vi.detect_foundry(Path(tmp))
            assert f is not None
            self.assertEqual((f.solc, f.src, f.via_ir, f.optimizer, f.bytecode_hash),
                             (None, "contracts", False, False, "ipfs"))

    def test_malformed_foundry_toml_is_still_foundry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "foundry.toml").write_text("[profile.default\n", encoding="utf-8")
            f = vi.detect_foundry(Path(tmp))
            assert f is not None
            self.assertTrue(any("not parsed" in n for n in f.notes))

    def test_lean_ident(self) -> None:
        self.assertEqual(vi.lean_ident("my-token"), "MyToken")
        self.assertEqual(vi.lean_ident("morpho_blue"), "MorphoBlue")
        self.assertEqual(vi.lean_ident("123"), "VerityProject123")
        self.assertEqual(vi.lean_ident("..."), "VerityProject")


class PinTests(unittest.TestCase):
    def resolve(self, fetch, ls_remote=no_remote, **kw):
        args = dict(repo=vi.DEFAULT_REPO, rev=None, toolchain=None, full=False,
                    latest_json=vi.DEFAULT_LATEST_JSON, fetch=fetch, ls_remote=ls_remote)
        args.update(kw)
        return vi.resolve_pin(**args)

    def test_latest_release_is_default(self) -> None:
        pin = self.resolve(fake_fetch({vi.DEFAULT_LATEST_JSON: latest_payload()}), main_remote)
        self.assertEqual((pin.rev, pin.sha, pin.toolchain, pin.is_release), ("v2026.12.21", SHA_REL, TOOLCHAIN, True))
        self.assertEqual(pin.warnings, [])

    def test_latest_json_from_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "latest.json"
            path.write_bytes(latest_payload(tag="v2027.01.03.1"))
            pin = self.resolve(fake_fetch({}), latest_json=str(path))
            self.assertEqual(pin.rev, "v2027.01.03.1")

    def test_fallback_to_main_with_warning(self) -> None:
        fetch = fake_fetch({core_toolchain_url(SHA_MAIN): b"leanprover/lean4:v4.36.0\n"})
        pin = self.resolve(fetch, main_remote)
        self.assertEqual((pin.rev, pin.toolchain, pin.is_release), (SHA_MAIN, TOOLCHAIN, False))
        self.assertTrue(pin.warnings and "not a snapshot release" in pin.warnings[0])
        self.assertIn("current main", pin.source)

    def test_no_release_and_no_remote_fails_closed(self) -> None:
        with self.assertRaisesRegex(vi.InitError, "pass --rev"):
            self.resolve(fake_fetch({}), no_remote)

    def test_explicit_rev_reads_its_toolchain(self) -> None:
        fetch = fake_fetch({core_toolchain_url("v2026.12.21"): b"leanprover/lean4:v4.36.0\n",
                            vi.DEFAULT_LATEST_JSON: latest_payload(tag="v9999.01.01")})
        pin = self.resolve(fetch, rev="v2026.12.21")
        self.assertEqual((pin.rev, pin.toolchain), ("v2026.12.21", TOOLCHAIN))
        self.assertNotIn(vi.DEFAULT_LATEST_JSON, fetch.calls)

    def test_full_reads_root_toolchain(self) -> None:
        fetch = fake_fetch({root_toolchain_url(SHA_MAIN): b"leanprover/lean4:v4.36.0\n"})
        pin = self.resolve(fetch, rev=SHA_MAIN, full=True)
        self.assertEqual((pin.toolchain, pin.sha), (TOOLCHAIN, SHA_MAIN))

    def test_unreadable_toolchain_fails_closed_unless_given(self) -> None:
        with self.assertRaisesRegex(vi.InitError, "--toolchain"):
            self.resolve(fake_fetch({}), rev=SHA_MAIN)
        pin = self.resolve(fake_fetch({}), rev=SHA_MAIN, toolchain="leanprover/lean4:v4.36.0")
        self.assertEqual(pin.toolchain, TOOLCHAIN)

    def test_rejects_malformed_latest_json_and_args(self) -> None:
        for payload in (b"{", b"[]", latest_payload(sha="xyz"), latest_payload(toolchain="lean4"),
                        latest_payload(tag="bad tag")):
            with self.subTest(payload=payload), self.assertRaises(vi.InitError):
                self.resolve(fake_fetch({vi.DEFAULT_LATEST_JSON: payload}), main_remote)
        with self.assertRaises(vi.InitError):
            self.resolve(fake_fetch({}), rev="main; rm -rf /")
        with self.assertRaises(vi.InitError):
            self.resolve(fake_fetch({}), rev=SHA_MAIN, toolchain="4.36")


def make_pin(rev: str = "v2026.12.21") -> vi.Pin:
    return vi.Pin(rev=rev, toolchain=TOOLCHAIN, source="test", sha=SHA_REL, is_release=True)


def scaffold(root: Path, **kw) -> vi.Scaffold:
    args = dict(root=root, project_dir=root / "verity", mode="native", full=False, lib="Demo", pin=make_pin(),
                repo=vi.DEFAULT_REPO, foundry=vi.detect_foundry(root), sol=None, contract=None, solc=None,
                lake_cache_toml=vi.LAKE_CACHE_TOML_FALLBACK)
    args.update(kw)
    return vi.build_scaffold(**args)


class GenerationTests(unittest.TestCase):
    def test_native_uses_full_verity_without_solc(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            s = scaffold(Path(tmp))
            self.assertEqual(set(s.files), {"lean-toolchain", "lakefile.toml", "lake-cache.toml", "Demo.lean",
                                            "Demo/Starter.lean", ".gitignore"})
            self.assertEqual(s.files["lean-toolchain"], TOOLCHAIN + "\n")
            lake = tomllib.loads(s.files["lakefile.toml"])
            self.assertEqual(lake["defaultTargets"], ["Demo"])
            # `verity_contract` needs `Contracts.Common` (EvmYul/Mathlib), absent from verity-core.
            self.assertEqual(lake["require"], [{"name": "verity", "git": vi.DEFAULT_REPO, "rev": "v2026.12.21"}])
            self.assertEqual(lake["lean_lib"], [{"name": "Demo"}])
            self.assertNotIn("input_dir", lake)
            starter = s.files["Demo/Starter.lean"]
            self.assertIn("import Contracts.Common", starter)
            self.assertIn("verity_contract Counter where", starter)
            self.assertNotIn("SolidityImport", starter)
            # No solc and no importer on the native path.
            steps = vi.install_steps(s)
            self.assertEqual(steps[:2], [["lake", "update"], ["lake", "exe", "cache", "get"]])
            self.assertEqual(steps[2][1:], [".lake/packages/verity/scripts/lake_cache_evmyul_mappings.py",
                                            "--fetch", "--mappings-only"])
            self.assertEqual(len(steps), 3)
            self.assertIsNone(s.solc)

    def test_full_requires_root_package(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            core = tomllib.loads(scaffold(Path(tmp), mode="import").files["lakefile.toml"])
            self.assertEqual(core["require"][0]["name"], "verity-core")
            self.assertEqual(core["require"][0]["subDir"], "packages/verity-core")
            lake = tomllib.loads(scaffold(Path(tmp), mode="import", full=True).files["lakefile.toml"])
            self.assertEqual(lake["require"][0]["name"], "verity")
            self.assertNotIn("subDir", lake["require"][0])

    def test_reserved_library_names(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(vi.InitError, "collides"):
                scaffold(Path(tmp), lib="Contracts")
            root = Path(tmp) / "verity"
            root.mkdir()
            self.assertEqual(vi.default_lib_name(root), "VerityProofs")

    def test_import_sample_non_foundry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            s = scaffold(Path(tmp), mode="import")
            self.assertIn("solidity/Counter.sol", s.files)
            starter = s.files["Demo/Starter.lean"]
            self.assertIn('solidity_import imported from "solidity" entry "Counter.sol" using build', starter)
            self.assertIn('solc := "0.8.34+commit.80d5c536"', starter)
            self.assertIn('evmVersion := "osaka"', starter)
            lake = tomllib.loads(s.files["lakefile.toml"])
            self.assertEqual(lake["lean_lib"][0]["needs"], ["soliditySources"])
            self.assertEqual(lake["input_dir"], [{"name": "soliditySources", "path": "solidity", "text": True,
                                                  "filter": {"extension": ["sol"]}}])
            steps = vi.install_steps(s)
            self.assertEqual(steps[0], ["lake", "update"])
            self.assertEqual(steps[1][1:], [".lake/packages/verity-core/scripts/setup_solc_import.py",
                                            "--version", "0.8.34", "--output", ".lake/solidity-import/solc-0.8.34"])

    def test_import_foundry_contract_uses_foundry_profile(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "foundry.toml").write_text(FOUNDRY_TOML, encoding="utf-8")
            (root / "src").mkdir()
            (root / "src" / "Token.sol").write_text("contract Token {}\n", encoding="utf-8")
            s = scaffold(root, mode="import", sol="src/Token.sol", full=True)
            self.assertNotIn("solidity/Counter.sol", s.files)
            starter = s.files["Demo/Starter.lean"]
            self.assertIn('solidity_import imported from ".." entry "src/Token.sol" using build', starter)
            self.assertIn("contract Token", starter)
            for line in ('solc := "0.8.24+commit.e11b9ed9"', 'evmVersion := "cancun"', "viaIR := true",
                         "optimizerRuns := some 1000", 'bytecodeHash := "none"'):
                self.assertIn(line, starter)
            lake = tomllib.loads(s.files["lakefile.toml"])
            self.assertEqual(lake["input_dir"][0]["path"], "../src")
            self.assertEqual(vi.install_steps(s)[2][1], ".lake/packages/verity/scripts/setup_solc_import.py")
            self.assertEqual(vi.install_steps(s)[2][3], "0.8.24")

    def test_unpinned_foundry_solc_falls_back_with_note(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "foundry.toml").write_text('[profile.default]\nsolc = "0.8.23"\n', encoding="utf-8")
            s = scaffold(root, mode="import")
            self.assertEqual(s.solc, "0.8.34")
            self.assertTrue(any("0.8.23" in n for n in s.notes))
            # Foundry's default target, optimizer off, ipfs metadata hash.
            starter = s.files["Demo/Starter.lean"]
            self.assertIn('evmVersion := "prague"', starter)
            self.assertIn("optimizerRuns := none", starter)
            self.assertIn('bytecodeHash := "ipfs"', starter)

    def test_rejections(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaisesRegex(vi.InitError, "only apply to --mode import"):
                scaffold(root, sol="x.sol")
            with self.assertRaisesRegex(vi.InitError, "not a .sol file"):
                scaffold(root, mode="import", sol="missing.sol")
            with self.assertRaisesRegex(vi.InitError, "not a pinned"):
                scaffold(root, mode="import", solc="0.8.23")
            with self.assertRaisesRegex(vi.InitError, "UpperCamelCase"):
                scaffold(root, lib="demo")
            outside = Path(tempfile.mkdtemp())
            try:
                (outside / "X.sol").write_text("contract X {}\n", encoding="utf-8")
                with self.assertRaisesRegex(vi.InitError, "must be inside|not a .sol"):
                    scaffold(root, mode="import", sol=str(outside / "X.sol"))
            finally:
                (outside / "X.sol").unlink()
                outside.rmdir()


class CliTests(unittest.TestCase):
    def fetch(self):
        return fake_fetch({vi.DEFAULT_LATEST_JSON: latest_payload()})

    def test_native_writes_and_never_installs_solc(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "my-app"
            root.mkdir()
            runner = Runner()
            code, out, err = run_quiet(["--root", str(root)], fetch=self.fetch(), ls_remote=no_remote, runner=runner)
            self.assertEqual(code, 0, err)
            self.assertIn("non-Foundry", out)
            self.assertIn("mode native", out)
            self.assertIn("verity (full)", out)
            self.assertTrue((root / "verity" / "MyApp" / "Starter.lean").is_file())
            self.assertEqual([c for c, _ in runner.calls][:2], [["lake", "update"], ["lake", "exe", "cache", "get"]])
            self.assertEqual(len(runner.calls), 3)
            self.assertIn("lake_cache_evmyul_mappings.py", runner.calls[2][0][1])
            self.assertEqual(runner.calls[0][1], root / "verity")
            self.assertNotIn("solc", out + err)
            self.assertFalse((root / "verity" / "solidity").exists())

    def test_native_main_fallback_reads_root_toolchain(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fetch = fake_fetch({root_toolchain_url(SHA_MAIN): b"leanprover/lean4:v4.36.0\n"})
            code, _, err = run_quiet(["--root", tmp, "--mode", "native", "--no-install"], fetch=fetch,
                                     ls_remote=main_remote)
            self.assertEqual(code, 0, err)
            self.assertIn(root_toolchain_url(SHA_MAIN), fetch.calls)

    def test_foundry_auto_import_installs_solc(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "foundry.toml").write_text(FOUNDRY_TOML, encoding="utf-8")
            runner = Runner()
            code, out, err = run_quiet(["--root", str(root), "--dir", "proofs", "--name", "Demo"],
                                       fetch=self.fetch(), ls_remote=no_remote, runner=runner)
            self.assertEqual(code, 0, err)
            self.assertIn("Foundry repository", out)
            self.assertIn("mode import", out)
            self.assertTrue((root / "proofs" / "solidity" / "Counter.sol").is_file())
            self.assertEqual(len(runner.calls), 3)
            self.assertIn("setup_solc_import.py", runner.calls[1][0][1])
            # Then the R2 cache mappings of the pinned verity-core revision.
            self.assertEqual(runner.calls[2][0][1:], [".lake/packages/verity-core/scripts/lake_cache_evmyul_mappings.py",
                                                      "--fetch", "--mappings-only"])
            self.assertIn("verity-core", out)

    def test_revision_without_consumer_fetch_skips_cache_step(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            runner = Runner(legacy_fetch=True)
            code, out, err = run_quiet(["--root", tmp, "--mode", "import"], fetch=self.fetch(),
                                       ls_remote=no_remote, runner=runner)
            self.assertEqual(code, 0, err)
            self.assertIn("predates the downstream .olean cache", err)
            self.assertFalse(any(vi.is_cache_fetch(c) for c, _ in runner.calls))
            self.assertIn("Next steps:", out)

    def test_cache_fetch_failure_is_not_fatal_but_other_steps_are(self) -> None:
        class FailingRunner(Runner):
            def __init__(self, failing: str) -> None:
                super().__init__()
                self.failing = failing

            def __call__(self, cmd: list[str], cwd: Path) -> int:
                super().__call__(cmd, cwd)
                return 1 if any(self.failing in part for part in cmd) else 0

        with tempfile.TemporaryDirectory() as tmp:
            runner = FailingRunner("lake_cache_evmyul_mappings.py")
            code, out, err = run_quiet(["--root", tmp, "--mode", "import"], fetch=self.fetch(),
                                       ls_remote=no_remote, runner=runner)
            self.assertEqual(code, 0, err)
            self.assertIn("will compile Verity locally", err)
            self.assertIn("Next steps:", out)
        with tempfile.TemporaryDirectory() as tmp:
            runner = FailingRunner("setup_solc_import.py")
            code, _, err = run_quiet(["--root", tmp, "--mode", "import"], fetch=self.fetch(),
                                     ls_remote=no_remote, runner=runner)
            self.assertEqual(code, 1)
            self.assertIn("failed with exit status 1", err)
            self.assertEqual(len(runner.calls), 2)

    def test_refuses_overwrite_without_force(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "verity").mkdir()
            (root / "verity" / "lakefile.toml").write_text("mine\n", encoding="utf-8")
            code, _, err = run_quiet(["--root", str(root), "--no-install"], fetch=self.fetch(), ls_remote=no_remote)
            self.assertEqual(code, 1)
            self.assertIn("refusing to overwrite", err)
            self.assertEqual((root / "verity" / "lakefile.toml").read_text(encoding="utf-8"), "mine\n")
            self.assertFalse((root / "verity" / "lean-toolchain").exists())
            code, _, err = run_quiet(["--root", str(root), "--no-install", "--force"], fetch=self.fetch(),
                                     ls_remote=no_remote)
            self.assertEqual(code, 0, err)
            self.assertIn("verity", (root / "verity" / "lakefile.toml").read_text(encoding="utf-8"))
            self.assertNotEqual((root / "verity" / "lakefile.toml").read_text(encoding="utf-8"), "mine\n")

    def test_dry_run_writes_nothing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            runner = Runner()
            code, out, err = run_quiet(["--root", str(root), "--dry-run", "--mode", "import"], fetch=self.fetch(),
                                       ls_remote=no_remote, runner=runner)
            self.assertEqual(code, 0, err)
            self.assertIn("would write", out)
            self.assertIn("would run", out)
            self.assertFalse((root / "verity").exists())
            self.assertEqual(runner.calls, [])

    def test_main_fallback_is_printed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fetch = fake_fetch({core_toolchain_url(SHA_MAIN): b"leanprover/lean4:v4.36.0\n"})
            code, out, err = run_quiet(["--root", tmp, "--mode", "import", "--no-install"], fetch=fetch,
                                       ls_remote=main_remote)
            self.assertEqual(code, 0, err)
            self.assertIn("warning: no published Verity release", err)
            self.assertIn(SHA_MAIN, out)
            lake = tomllib.loads((Path(tmp) / "verity" / "lakefile.toml").read_text(encoding="utf-8"))
            self.assertEqual(lake["require"][0]["rev"], SHA_MAIN)

    def test_dir_must_be_subdirectory(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            code, _, err = run_quiet(["--root", tmp, "--dir", "."], fetch=self.fetch(), ls_remote=no_remote)
            self.assertEqual(code, 1)
            self.assertIn("subdirectory", err)

    def test_failed_install_step_reports(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            code, _, err = run_quiet(["--root", tmp], fetch=self.fetch(), ls_remote=no_remote,
                                     runner=lambda cmd, cwd: 3)
            self.assertEqual(code, 1)
            self.assertIn("exit status 3", err)


if __name__ == "__main__":
    unittest.main()
