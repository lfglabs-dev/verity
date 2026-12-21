#!/usr/bin/env python3
"""Tests for scripts/materialize_lake_packages.py (zero-Lake package hydration)."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parent
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import materialize_lake_packages as mlp

MANIFEST = {
    "version": "1.0.0",
    "packagesDir": ".lake/packages",
    "packages": [],
}


def _git(*args: str, cwd: Path) -> None:
    env = dict(
        os.environ,
        GIT_AUTHOR_NAME="test",
        GIT_AUTHOR_EMAIL="test@example.com",
        GIT_COMMITTER_NAME="test",
        GIT_COMMITTER_EMAIL="test@example.com",
    )
    subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, env=env)


def _init_source_repo(path: Path, commits: int = 1) -> list[str]:
    path.mkdir(parents=True)
    _git("init", "-q", str(path), cwd=path)
    revs = []
    for i in range(commits):
        (path / f"file-{i}.txt").write_text(f"content {i}\n", encoding="utf-8")
        _git("add", "-A", cwd=path)
        _git("commit", "-q", "-m", f"commit {i}", cwd=path)
        revs.append(
            subprocess.run(
                ["git", "rev-parse", "HEAD"], cwd=path, check=True, capture_output=True, text=True
            ).stdout.strip()
        )
    return revs


class MaterializeLakePackagesTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.source = self.root / "source-repo"
        self.revs = _init_source_repo(self.source, commits=2)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _write_manifest(self, packages: list[dict], packages_dir: str = ".lake/packages") -> None:
        manifest = dict(MANIFEST, packagesDir=packages_dir, packages=packages)
        (self.root / "lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")

    def _entry(self, name: str = "fixture", rev: str | None = None) -> dict:
        return {
            "type": "git",
            "name": name,
            "url": str(self.source),
            "rev": rev or self.revs[0],
            "manifestFile": "lake-manifest.json",
            "inputRev": rev or self.revs[0],
        }

    def _pkg_dir(self, name: str = "fixture") -> Path:
        return self.root / ".lake" / "packages" / name

    def test_hydrates_git_packages_from_manifest(self) -> None:
        self._write_manifest([self._entry()])
        self.assertEqual(mlp.materialize_packages(self.root), 0)
        pkg = self._pkg_dir("fixture")
        self.assertEqual(mlp.checked_out_rev(pkg), self.revs[0])
        self.assertTrue((pkg / "file-0.txt").is_file())

    def test_uses_packages_dir_from_manifest(self) -> None:
        self._write_manifest([self._entry()], packages_dir="custom/packages")
        self.assertEqual(mlp.materialize_packages(self.root), 0)
        self.assertEqual(
            mlp.checked_out_rev(self.root / "custom" / "packages" / "fixture"), self.revs[0]
        )

    def test_skips_checkouts_already_at_rev(self) -> None:
        self._write_manifest([self._entry()])
        self.assertEqual(mlp.materialize_packages(self.root), 0)
        # The source repo disappears: an already-materialized checkout must be
        # skipped without any network access.
        self.source.rename(self.root / "gone")
        self.assertEqual(mlp.materialize_packages(self.root), 0)
        self.assertEqual(mlp.checked_out_rev(self._pkg_dir("fixture")), self.revs[0])

    def test_rematerializes_stale_checkout_at_new_rev(self) -> None:
        self._write_manifest([self._entry(rev=self.revs[0])])
        self.assertEqual(mlp.materialize_packages(self.root), 0)
        self._write_manifest([self._entry(rev=self.revs[1])])
        self.assertEqual(mlp.materialize_packages(self.root), 0)
        self.assertEqual(mlp.checked_out_rev(self._pkg_dir("fixture")), self.revs[1])
        self.assertTrue((self._pkg_dir("fixture") / "file-1.txt").is_file())

    def test_fetch_retries_three_times_with_configured_delays(self) -> None:
        self._write_manifest([self._entry()])
        sleeps: list[int] = []

        def fake_run(argv, **kwargs):
            if "fetch" in argv:
                return subprocess.CompletedProcess(argv, 128, "", "network unreachable")
            return subprocess.CompletedProcess(argv, 0, "", "")

        with patch.object(mlp, "FETCH_RETRY_DELAYS", (7, 8, 9)), \
             patch.object(mlp.subprocess, "run", side_effect=fake_run), \
             patch.object(mlp.time, "sleep", side_effect=sleeps.append):
            with self.assertRaisesRegex(mlp.HydrationError, "could not fetch"):
                mlp.materialize_packages(self.root)
        self.assertEqual(sleeps, [7, 8, 9])

    def test_non_git_entries_are_ignored(self) -> None:
        self._write_manifest([self._entry(), {"type": "path", "name": "local", "url": "", "rev": ""}])
        self.assertEqual(mlp.materialize_packages(self.root), 0)
        self.assertTrue(mlp.checked_out_rev(self._pkg_dir("fixture")))
        self.assertIsNone(mlp.checked_out_rev(self._pkg_dir("local")))

    def test_missing_manifest_fails(self) -> None:
        with self.assertRaisesRegex(mlp.HydrationError, "missing"):
            mlp.materialize_packages(self.root)

    def test_cli_reports_hydration_summary(self) -> None:
        self._write_manifest([self._entry()])
        result = subprocess.run(
            ["python3", str(Path(mlp.__file__).resolve()), "--root", str(self.root)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("1 materialized", result.stdout)


if __name__ == "__main__":
    unittest.main()
