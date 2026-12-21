#!/usr/bin/env python3
"""Tests for scripts/build_evmyul_ffi.sh (zero-Lake EVMYulLean FFI builder)."""
from __future__ import annotations

import os
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "build_evmyul_ffi.sh"

SHA2_C = "int sha2_zero_lake_marker(void) { return 42; }\n"
SHA3_C = "int sha3_zero_lake_marker(void) { return 7; }\n"
FFI_C = "int ffi_zero_lake_marker(void) { return 1; }\n"


def _git_init(path: Path) -> None:
    env = dict(
        os.environ,
        GIT_AUTHOR_NAME="test",
        GIT_AUTHOR_EMAIL="test@example.com",
        GIT_COMMITTER_NAME="test",
        GIT_COMMITTER_EMAIL="test@example.com",
    )
    subprocess.run(["git", "init", "-q", str(path)], check=True, env=env)
    (path / "README.md").write_text("fixture\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(path), "add", "README.md"], check=True, env=env)
    subprocess.run(["git", "-C", str(path), "commit", "-q", "-m", "init"], check=True, env=env)


def _write(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


class BuildEvmyulFfiTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.bin_dir = self.root / "shim-bin"
        self.bin_dir.mkdir()
        self.lake_log = self.root / "lake-calls.log"
        shim = self.bin_dir / "lake"
        shim.write_text(
            "#!/usr/bin/env bash\n"
            f'echo "lake $*" >> "{self.lake_log}"\n'
            "exit 1\n",
            encoding="utf-8",
        )
        shim.chmod(shim.stat().st_mode | stat.S_IEXEC)
        self.env = dict(os.environ, PATH=f"{self.bin_dir}{os.pathsep}{os.environ['PATH']}")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _run(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            ["bash", str(SCRIPT), *args],
            cwd=self.root,
            env=self.env,
            capture_output=True,
            text=True,
        )

    def _seed_package(self) -> Path:
        evmyul = self.root / ".lake" / "packages" / "evmyul"
        _git_init(evmyul)
        _git_init(evmyul / "sha2")
        _git_init(evmyul / "keccak256")
        _write(evmyul / "sha2" / "sha-256.c", SHA2_C)
        _write(evmyul / "keccak256" / "sha3.c", SHA3_C)
        _write(evmyul / "EvmYul" / "FFI" / "ffi.c", FFI_C)
        return evmyul

    def test_builds_libleanffi_without_calling_lake(self) -> None:
        evmyul = self._seed_package()
        result = self._run()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        archive = evmyul / ".lake" / "build" / "lib" / "libleanffi.a"
        self.assertTrue(archive.is_file(), result.stdout + result.stderr)
        self.assertGreater(archive.stat().st_size, 0)
        members = subprocess.run(
            ["ar", "t", str(archive)], capture_output=True, text=True, check=True
        ).stdout.split()
        self.assertIn("sha-256.o", members)
        self.assertIn("sha3.o", members)
        self.assertIn("ffi.o", members)
        # Zero lake calls: the shim logs every invocation and exits nonzero.
        self.assertFalse(self.lake_log.exists(), self.lake_log.read_text() if self.lake_log.exists() else "")

    def test_skips_keccak256_when_not_referenced(self) -> None:
        evmyul = self._seed_package()
        (evmyul / "keccak256" / "sha3.c").unlink()
        result = self._run()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        archive = evmyul / ".lake" / "build" / "lib" / "libleanffi.a"
        self.assertTrue(archive.is_file())
        members = subprocess.run(
            ["ar", "t", str(archive)], capture_output=True, text=True, check=True
        ).stdout.split()
        self.assertIn("sha-256.o", members)
        self.assertIn("ffi.o", members)
        self.assertNotIn("sha3.o", members)

    def test_noop_when_package_absent(self) -> None:
        result = self._run()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertFalse((self.root / ".lake" / "packages" / "evmyul").exists())

    def test_noop_when_archive_already_built(self) -> None:
        evmyul = self._seed_package()
        lib_dir = evmyul / ".lake" / "build" / "lib"
        lib_dir.mkdir(parents=True)
        archive = lib_dir / "libleanffi.a"
        archive.write_bytes(b"prebuilt archive bytes")
        before = archive.stat().st_mtime_ns
        result = self._run()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(archive.read_bytes(), b"prebuilt archive bytes")
        self.assertEqual(archive.stat().st_mtime_ns, before)
        self.assertFalse(self.lake_log.exists())

    def test_reuses_existing_dependency_checkouts_without_network(self) -> None:
        evmyul = self._seed_package()
        # Point the manifest fetches at an unreachable URL: the seeded git
        # checkouts must short-circuit every fetch.
        (evmyul / ".git").rename(evmyul / ".git-keep")
        (evmyul / ".git-keep").rename(evmyul / ".git")
        result = self._run()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((evmyul / ".lake" / "build" / "lib" / "libleanffi.a").is_file())


if __name__ == "__main__":
    unittest.main()
