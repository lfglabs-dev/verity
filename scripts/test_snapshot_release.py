#!/usr/bin/env python3
"""Tests for the daily snapshot release planner and workflow (#3131)."""

from __future__ import annotations

import contextlib
import datetime as dt
import hashlib
import io
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import lake_cache_evmyul_mappings as lcm  # noqa: E402
import snapshot_release as sr  # noqa: E402

ROOT = SCRIPT_DIR.parent
WORKFLOW = ROOT / ".github" / "workflows" / "snapshot-release.yml"

A, B, C, D = ("a" * 40, "b" * 40, "c" * 40, "d" * 40)
DAY = dt.date(2026, 12, 20)


def job(name: str, conclusion: str | None, job_id: int = 1, status: str = "completed") -> dict:
    return {"name": name, "id": job_id, "status": status, "conclusion": conclusion}


GREEN = [job("checks", "success", 1), job("ci-gate", "success", 2), job("build", "success", 3)]


class FakeGitHub:
    """In-memory stand-in for `snapshot_release.GitHub` (same query methods)."""

    def __init__(
        self,
        commits: list[str],
        runs: list[dict[str, Any]],
        jobs: dict[int, list[dict[str, Any]]],
        tags: dict[str, str] | None = None,
        on_main: set[str] | None = None,
    ) -> None:
        self.repo = "lfglabs-dev/verity"
        self.commits = commits
        self.runs = runs
        self.jobs = jobs
        self.tags = tags or {}
        self.on_main = set(commits) if on_main is None else on_main
        self.files = {
            "lean-toolchain": "leanprover/lean4:v4.36.0\n",
            "lake-manifest.json": json.dumps(
                {"packages": [{"name": "mathlib", "rev": "m" * 40}, {"name": "evmyul", "rev": "e" * 40}]}
            ),
            "lake-cache.toml": (
                '[cache]\ndefaultService = "verity"\n[[cache.service]]\nname = "verity"\n'
                'kind = "s3"\nartifactEndpoint = "https://verity.lfg.rs/a0"\n'
                'revisionEndpoint = "https://verity.lfg.rs/r0"\n'
            ),
        }
        self.jobs_requested: list[int] = []

    def branch_commits(self, branch: str, limit: int) -> list[str]:
        return self.commits[:limit]

    def resolve_commit(self, ref: str) -> str | None:
        matches = [c for c in self.commits + list(self.on_main) if c.startswith(ref)]
        return matches[0] if matches else (ref if sr.SHA_RE.match(ref) else None)

    def on_branch(self, sha: str, branch: str) -> bool:
        return sha in self.on_main

    def verify_runs(self, branch: str, head_sha: str | None = None, limit: int = 300) -> list[dict]:
        return [r for r in self.runs if head_sha is None or r["head_sha"] == head_sha]

    def run_jobs(self, run_id: int) -> list[dict[str, Any]]:
        self.jobs_requested.append(run_id)
        return self.jobs.get(run_id, [])

    def tag_targets(self) -> dict[str, str]:
        return dict(self.tags)

    def file_at(self, path: str, ref: str) -> str:
        return self.files[path]


def run(run_id: int, sha: str, status: str = "completed") -> dict:
    return {"id": run_id, "head_sha": sha, "status": status, "html_url": f"https://x/runs/{run_id}"}


def all_present(url: str) -> str:
    return "present"


class TagTests(unittest.TestCase):
    def test_snapshot_tag_shape(self) -> None:
        for good in ("v2026.12.20", "v2026.12.20.1", "v2026.12.20.12"):
            self.assertTrue(sr.is_snapshot_tag(good), good)
        for bad in ("v2026.12.20.0", "v2026.13.01", "v2026.02.30", "2026.12.20", "v2026.1.2",
                    "v2026.12.20-rc1", "cache-main", "latest", "v4.36.0"):
            self.assertFalse(sr.is_snapshot_tag(bad), bad)

    def test_next_tag_uses_first_free_suffix(self) -> None:
        self.assertEqual(sr.next_snapshot_tag(DAY, []), "v2026.12.20")
        self.assertEqual(sr.next_snapshot_tag(DAY, ["v2026.12.13"]), "v2026.12.20")
        self.assertEqual(sr.next_snapshot_tag(DAY, ["v2026.12.20"]), "v2026.12.20.1")
        self.assertEqual(
            sr.next_snapshot_tag(DAY, ["v2026.12.20", "v2026.12.20.1", "v2026.12.20.3"]),
            "v2026.12.20.2",
        )

    def test_snapshot_tags_by_sha_ignores_other_tags(self) -> None:
        grouped = sr.snapshot_tags_by_sha(
            {"v2026.12.20": A, "v2026.12.13.1": A, "cache-main": B, "v4.36.0": B}
        )
        self.assertEqual(grouped, {A: ["v2026.12.13.1", "v2026.12.20"]})


class VerificationTests(unittest.TestCase):
    def test_both_required_jobs_must_succeed(self) -> None:
        self.assertTrue(sr.required_jobs_status(GREEN)[0])
        for broken in (
            [job("checks", "success"), job("ci-gate", "failure", 2)],
            [job("checks", "skipped"), job("ci-gate", "success", 2)],
            [job("checks", "success")],
            [job("checks", "success"), job("ci-gate", None, 2, status="in_progress")],
            [job("checks", "cancelled"), job("ci-gate", "success", 2)],
        ):
            ok, status = sr.required_jobs_status(broken)
            self.assertFalse(ok, status)

    def test_newest_job_attempt_wins(self) -> None:
        jobs = [job("checks", "success", 1), job("ci-gate", "success", 2), job("ci-gate", "failure", 9)]
        self.assertFalse(sr.required_jobs_status(jobs)[0])
        jobs = [job("checks", "success", 1), job("ci-gate", "failure", 2), job("ci-gate", "success", 9)]
        self.assertTrue(sr.required_jobs_status(jobs)[0])

    def test_newest_run_per_sha_wins(self) -> None:
        latest = sr.latest_run_by_sha([run(10, A), run(30, A), run(20, A), run(5, B)])
        self.assertEqual(latest[A]["id"], 30)
        self.assertEqual(latest[B]["id"], 5)

    def test_selects_newest_verified_commit_and_stops(self) -> None:
        runs = sr.latest_run_by_sha([run(1, A, status="in_progress"), run(2, B), run(3, C), run(4, D)])
        jobs = {2: [job("checks", "success"), job("ci-gate", "failure", 2)], 3: GREEN, 4: GREEN}
        requested: list[int] = []

        def fetch(run_id: int) -> list[dict]:
            requested.append(run_id)
            return jobs[run_id]

        chosen, considered = sr.select_verified_commit([A, B, C, D], runs, fetch)
        self.assertIsNotNone(chosen)
        assert chosen is not None
        self.assertEqual(chosen.sha, C)
        self.assertEqual([c.sha for c in considered], [A, B, C])
        self.assertEqual(requested, [2, 3])  # never looks past the first verified commit

    def test_commit_without_run_is_not_verified(self) -> None:
        chosen, considered = sr.select_verified_commit([A], {}, lambda _: GREEN)
        self.assertIsNone(chosen)
        self.assertIn("no Verify proofs run", considered[0].reason)

    def test_older_green_run_does_not_vouch_for_newer_failed_run(self) -> None:
        runs = sr.latest_run_by_sha([run(1, A), run(2, A)])
        jobs = {1: GREEN, 2: [job("checks", "success"), job("ci-gate", "failure", 2)]}
        chosen, _ = sr.select_verified_commit([A], runs, lambda rid: jobs[rid])
        self.assertIsNone(chosen)


    def test_docs_only_head_over_failed_lean_commit_is_not_selected(self) -> None:
        # B: Lean change whose run failed; A: docs-only on top (build skipped, ci-gate green).
        docs_only = [job("checks", "success", 1), job("ci-gate", "success", 2), job("build", "skipped", 3)]
        failed = [job("checks", "success", 1), job("ci-gate", "failure", 2), job("build", "failure", 3)]
        runs = sr.latest_run_by_sha([run(1, A), run(2, B), run(3, C)])
        jobs = {1: docs_only, 2: failed, 3: GREEN}
        chosen, considered = sr.select_verified_commit([A, B, C], runs, lambda rid: jobs[rid])
        assert chosen is not None
        self.assertEqual(chosen.sha, C)
        self.assertFalse(considered[0].verified)
        self.assertIn(B, considered[0].reason)

    def test_docs_only_head_over_missing_run_is_not_selected(self) -> None:
        docs_only = [job("checks", "success", 1), job("ci-gate", "success", 2), job("build", "skipped", 3)]
        runs = sr.latest_run_by_sha([run(1, A), run(3, C)])  # B's run superseded: none
        chosen, _ = sr.select_verified_commit([A, B, C], runs, lambda rid: {1: docs_only, 3: GREEN}[rid])
        assert chosen is not None
        self.assertEqual(chosen.sha, C)

    def test_docs_only_head_over_green_build_is_selected(self) -> None:
        docs_only = [job("checks", "success", 1), job("ci-gate", "success", 2), job("build", "skipped", 3)]
        runs = sr.latest_run_by_sha([run(1, A), run(2, B), run(3, C)])
        jobs = {1: docs_only, 2: docs_only, 3: GREEN}
        chosen, _ = sr.select_verified_commit([A, B, C], runs, lambda rid: jobs[rid])
        assert chosen is not None
        self.assertEqual(chosen.sha, A)

    def test_build_skipped_without_built_ancestor_is_not_selected(self) -> None:
        docs_only = [job("checks", "success", 1), job("ci-gate", "success", 2), job("build", "skipped", 3)]
        runs = sr.latest_run_by_sha([run(1, A), run(2, B)])
        chosen, considered = sr.select_verified_commit([A, B], runs, lambda _: docs_only)
        self.assertIsNone(chosen)
        self.assertIn("no build-verified ancestor", considered[0].reason)

    def test_built_head_after_superseded_runs_is_selected(self) -> None:
        runs = sr.latest_run_by_sha([run(1, A), run(3, C, status="completed")])
        chosen, _ = sr.select_verified_commit([A, B, C], runs, lambda rid: {1: GREEN, 3: GREEN}[rid])
        assert chosen is not None
        self.assertEqual(chosen.sha, A)

    def test_explicit_commit_over_unverified_gap_is_rejected(self) -> None:
        docs_only = [job("checks", "success", 1), job("ci-gate", "success", 2), job("build", "skipped", 3)]
        failed = [job("checks", "success", 1), job("ci-gate", "failure", 2), job("build", "failure", 3)]
        runs = sr.latest_run_by_sha([run(1, A), run(2, B), run(3, C), run(4, D)])
        jobs = {1: GREEN, 2: docs_only, 3: failed, 4: GREEN}
        chosen, considered = sr.select_verified_commit([A, B, C, D], runs, lambda rid: jobs[rid], start=B)
        self.assertIsNone(chosen)
        self.assertIn(C, considered[-1].reason)
        chosen, _ = sr.select_verified_commit([A, B, C, D], runs, lambda rid: jobs[rid], start=D)
        assert chosen is not None
        self.assertEqual(chosen.sha, D)
        chosen, considered = sr.select_verified_commit([A, B], runs, lambda rid: jobs[rid], start=C)
        self.assertIsNone(chosen)


    def test_first_parent_chain_skips_merged_branch_commits(self) -> None:
        def c(sha: str, *parents: str) -> dict:
            return {"sha": sha, "parents": [{"sha": p} for p in parents]}
        # A = merge(B, X); X is a PR-branch commit; B -> C.
        listing = [c(A, B, "x" * 40), c("x" * 40, C), c(B, C), c(C, D), c(D)]
        self.assertEqual(sr.first_parent_chain(listing, 10), [A, B, C, D])
        self.assertEqual(sr.first_parent_chain(listing, 2), [A, B])
        self.assertEqual(sr.first_parent_chain([], 5), [])


class CacheLayoutTests(unittest.TestCase):
    def test_probed_scopes_match_the_fetcher_and_publisher(self) -> None:
        self.assertEqual(sr.ROOT_SCOPE_PREFIX, lcm.VERITY_PACKAGE_SCOPES["verity"])
        self.assertEqual(sr.CORE_SCOPE_PREFIX, lcm.VERITY_PACKAGE_SCOPES["verity-core"])
        self.assertEqual(sr.DEP_SCOPE_PREFIX, lcm.DEP_SCOPE_PREFIX)
        urls = dict(sr.cache_mapping_urls("https://x/r0/", A, "v4.36.0", [("evmyul", B)]))
        self.assertEqual(urls["verity"], f"https://x/r0/lfglabs-dev/verity/v4.36.0/{A}.jsonl")
        self.assertEqual(urls["verity-core"], f"https://x/r0/lfglabs-dev/verity-core/v4.36.0/{A}.jsonl")
        self.assertEqual(urls["evmyul"], f"https://x/r0/lfglabs-dev/verity-deps/evmyul/v4.36.0/{B}.jsonl")
        workflow = (sr.ROOT / ".github" / "workflows" / "lake-r2-cache.yml").read_text(encoding="utf-8")
        for scope in ("lfglabs-dev/verity/${TOOLCHAIN_TAG}", "lfglabs-dev/verity-core/${TOOLCHAIN_TAG}",
                      "lfglabs-dev/verity-deps/${pkg}/${TOOLCHAIN_TAG}"):
            self.assertIn(scope, workflow)


class PlanTests(unittest.TestCase):
    def test_latest_verified_plan(self) -> None:
        gh = FakeGitHub([A, B], [run(1, A, "in_progress"), run(2, B)], {2: GREEN},
                        tags={"v2026.12.20": D})
        plan = sr.make_plan(gh, today=DAY, probe=all_present)
        self.assertFalse(plan["skip"])
        self.assertEqual(plan["sha"], B)
        self.assertEqual(plan["tag"], "v2026.12.20.1")
        self.assertEqual(plan["toolchain"], "leanprover/lean4:v4.36.0")
        self.assertEqual(plan["cache"]["status"], "complete")
        urls = [m["url"] for m in plan["cache"]["mappings"]]
        self.assertEqual(urls[0], f"https://verity.lfg.rs/r0/lfglabs-dev/verity/v4.36.0/{B}.jsonl")
        self.assertIn(f"https://verity.lfg.rs/r0/lfglabs-dev/verity-deps/mathlib/v4.36.0/{'m' * 40}.jsonl", urls)

    def test_already_tagged_commit_is_skipped(self) -> None:
        gh = FakeGitHub([A], [run(1, A)], {1: GREEN}, tags={"v2026.12.13": A})
        plan = sr.make_plan(gh, today=DAY, probe=all_present)
        self.assertTrue(plan["skip"])
        self.assertEqual(plan["tag"], "v2026.12.13")
        self.assertIn("already tagged", plan["reason"])

    def test_never_releases_a_commit_older_than_a_released_one(self) -> None:
        # A is released, then its Verify run is re-run: B is the newest verified commit.
        gh = FakeGitHub([A, B], [run(1, A, "in_progress"), run(2, B)], {2: GREEN}, tags={"v2026.12.19": A})
        plan = sr.make_plan(gh, today=DAY, probe=all_present)
        self.assertTrue(plan["skip"])
        self.assertEqual((plan["sha"], plan["tag"]), (B, "v2026.12.19"))
        self.assertIn("is older than", plan["reason"])
        # An older released commit does not block a newer one, nor does a non-snapshot tag.
        gh = FakeGitHub([A, B, C], [run(1, A, "in_progress"), run(2, B)], {2: GREEN},
                        tags={"v2026.12.19": C, "v1.0.0": A})
        self.assertFalse(sr.make_plan(gh, today=DAY, probe=all_present)["skip"])
        # An explicit commit stays allowed.
        gh = FakeGitHub([A, B], [run(1, A), run(2, B)], {1: GREEN, 2: GREEN}, tags={"v2026.12.19": A})
        self.assertFalse(sr.make_plan(gh, sha=B, today=DAY, probe=all_present)["skip"])

    def test_no_verified_commit_fails_closed(self) -> None:
        gh = FakeGitHub([A], [run(1, A)], {1: [job("checks", "failure"), job("ci-gate", "failure", 2)]})
        with self.assertRaisesRegex(sr.PlanError, "no verified commit"):
            sr.make_plan(gh, today=DAY, probe=all_present)

    def test_explicit_sha_must_be_verified_and_on_main(self) -> None:
        gh = FakeGitHub([A, B], [run(1, A), run(2, B)], {1: [job("checks", "failure")], 2: GREEN},
                        on_main={A, B})
        with self.assertRaisesRegex(sr.PlanError, "not verified"):
            sr.make_plan(gh, sha=A, today=DAY, probe=all_present)
        plan = sr.make_plan(gh, sha=B, today=DAY, probe=all_present)
        self.assertEqual((plan["sha"], plan["selection"]), (B, "explicit"))
        off_main = FakeGitHub([A], [run(3, C)], {3: GREEN}, on_main={A})
        with self.assertRaisesRegex(sr.PlanError, "not on main"):
            sr.make_plan(off_main, sha=C, today=DAY, probe=all_present)

    def test_explicit_tag_validation(self) -> None:
        gh = FakeGitHub([A], [run(1, A)], {1: GREEN}, tags={"v2026.12.20": D})
        with self.assertRaisesRegex(sr.PlanError, "not of the form"):
            sr.make_plan(gh, tag="v1.0.0", today=DAY, probe=all_present)
        with self.assertRaisesRegex(sr.PlanError, "already exists"):
            sr.make_plan(gh, tag="v2026.12.20", today=DAY, probe=all_present)
        plan = sr.make_plan(gh, tag="v2026.12.21", today=DAY, probe=all_present)
        self.assertEqual(plan["tag"], "v2026.12.21")

    def test_cache_status_is_reported_not_fatal(self) -> None:
        gh = FakeGitHub([A], [run(1, A)], {1: GREEN})
        plan = sr.make_plan(gh, today=DAY, probe=lambda url: "missing" if "/verity/" in url else "present")
        self.assertEqual(plan["cache"]["status"], "partial")
        plan = sr.make_plan(gh, today=DAY, probe=lambda url: "unknown")
        self.assertEqual(plan["cache"]["status"], "unknown")
        self.assertFalse(plan["skip"])

    def test_cache_summary(self) -> None:
        s = lambda *xs: sr.summarize_cache([{"status": x} for x in xs])  # noqa: E731
        self.assertEqual(s("present", "present"), "complete")
        self.assertEqual(s("present", "missing"), "partial")
        self.assertEqual(s("missing", "missing"), "missing")
        self.assertEqual(s("missing", "unknown"), "unknown")
        self.assertEqual(s(), "unknown")


class AssetTests(unittest.TestCase):
    def _plan(self) -> dict:
        gh = FakeGitHub([A], [run(1, A)], {1: GREEN})
        return sr.make_plan(gh, today=DAY, probe=all_present)

    def _dist(self, root: Path) -> Path:
        dist = root / "dist"
        dist.mkdir()
        for target in ("linux-x86_64", "darwin-arm64"):
            name = f"verity-import-check-{target}.tar.gz"
            data = target.encode()
            (dist / name).write_bytes(data)
            (dist / f"{name}.sha256").write_text(f"{hashlib.sha256(data).hexdigest()}  {name}\n")
        return dist

    def test_assets_and_latest_json(self) -> None:
        plan = self._plan()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            latest = sr.write_assets(plan, self._dist(root), out)
            self.assertEqual(
                sorted(p.name for p in out.iterdir()),
                ["SHA256SUMS.txt", "latest.json", "lean-toolchain",
                 "verity-import-check-darwin-arm64.tar.gz", "verity-import-check-linux-x86_64.tar.gz"],
            )
            on_disk = json.loads((out / "latest.json").read_text())
            self.assertEqual(on_disk, latest)
            self.assertEqual(set(latest), {"schema", "tag", "sha", "toolchain", "verify_run", "binaries", "cache"})
            self.assertEqual((latest["tag"], latest["sha"]), ("v2026.12.20", A))
            self.assertEqual((out / "lean-toolchain").read_text(), "leanprover/lean4:v4.36.0\n")
            self.assertEqual({b["target"] for b in latest["binaries"]}, {"linux-x86_64", "darwin-arm64"})
            self.assertTrue(all(b["url"].startswith(
                "https://github.com/lfglabs-dev/verity/releases/download/v2026.12.20/")
                for b in latest["binaries"]))
            notes = sr.render_release_notes(plan, latest["binaries"])
            self.assertIn(A, notes)
            self.assertIn('require verity from git "https://github.com/lfglabs-dev/verity.git" @ "v2026.12.20"', notes)
            self.assertIn("leanprover/lean4:v4.36.0", notes)

    def test_assets_report_the_cache_published_after_the_plan(self) -> None:
        gh = FakeGitHub([A], [run(1, A)], {1: GREEN})
        plan = sr.make_plan(gh, today=DAY, probe=lambda url: "missing")
        self.assertEqual(plan["cache"]["status"], "missing")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "plan.json").write_text(json.dumps(plan))
            argv = ["assets", "--plan", str(root / "plan.json"), "--dist", str(self._dist(root)),
                    "--out", str(root / "out"), "--notes", str(root / "notes.md")]
            with mock.patch.object(sr, "http_status", all_present), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(sr.main(argv), 0)
            latest = json.loads((root / "out" / "latest.json").read_text())
            self.assertEqual(latest["cache"]["status"], "complete")
            self.assertEqual(set(latest["cache"]["mappings"].values()), {"present"})
            self.assertIn("**complete**", (root / "notes.md").read_text())

    def test_bad_checksum_or_skip_plan_rejected(self) -> None:
        plan = self._plan()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dist = self._dist(root)
            (dist / "verity-import-check-linux-x86_64.tar.gz").unlink()
            with self.assertRaisesRegex(sr.PlanError, "missing archive"):
                sr.write_assets(plan, dist, root / "out")
            with self.assertRaisesRegex(sr.PlanError, "skip"):
                sr.write_assets({**plan, "skip": True}, dist, root / "out")
            empty = root / "empty"
            empty.mkdir()
            with self.assertRaisesRegex(sr.PlanError, "no verity-import-check"):
                sr.write_assets(plan, empty, root / "out")


class WorkflowTests(unittest.TestCase):
    def setUp(self) -> None:
        self.text = WORKFLOW.read_text(encoding="utf-8")

    def test_triggers(self) -> None:
        self.assertEqual(re.findall(r"- cron: '([^']*)'", self.text), ["0 1 * * *"])
        self.assertRegex(self.text, r"(?m)^  workflow_dispatch:\n    inputs:")
        for name in ("sha", "tag", "dry_run"):
            self.assertRegex(self.text, rf"(?m)^      {name}:$")
        self.assertNotRegex(self.text, r"(?m)^  (push|pull_request|pull_request_target):")

    def test_permissions_are_minimal(self) -> None:
        self.assertRegex(self.text, r"(?m)^permissions:\n  contents: read\n")
        # contents: write appears exactly once, on the publishing job.
        self.assertEqual(self.text.count("contents: write"), 1)
        release = self.text[self.text.index("\n  release:\n"):]
        self.assertIn("contents: write", release)
        # The R2 write key is passed, by name, only to the cache-publishing job.
        cache = self.text[self.text.index("\n  publish-cache:\n"):self.text.index("\n  release:\n")]
        self.assertEqual(
            sorted(re.findall(r"secrets\.(\w+)", self.text)), ["LAKE_CACHE_KEY", "LAKE_CACHE_S3_ENDPOINT"]
        )
        self.assertEqual(len(re.findall(r"secrets\.", cache)), 2)
        self.assertNotIn("secrets: inherit", self.text)

    def test_release_waits_for_the_cache_of_the_same_commit(self) -> None:
        cache = self.text[self.text.index("\n  publish-cache:\n"):self.text.index("\n  release:\n")]
        self.assertIn("uses: ./.github/workflows/lake-r2-cache.yml", cache)
        self.assertIn("ref: ${{ needs.plan.outputs.sha }}", cache)
        self.assertIn("if: needs.plan.outputs.publish == 'true'", cache)
        release = self.text[self.text.index("\n  release:\n"):]
        self.assertIn("needs: [plan, build-cli, publish-cache]", release)
        self.assertNotRegex(self.text, r"always\(\)|!cancelled\(\)|continue-on-error")

    def test_publish_is_gated(self) -> None:
        self.assertIn("python3 scripts/snapshot_release.py", self.text)
        self.assertIn("uses: ./.github/workflows/importer-cli-build.yml", self.text)
        self.assertIn("ref: ${{ needs.plan.outputs.sha }}", self.text)
        self.assertEqual(self.text.count("if: needs.plan.outputs.publish == 'true'"), 3)
        self.assertIn('refs/heads/main', self.text)
        self.assertIn("--draft", self.text)
        self.assertIn("--latest", self.text)
        # Never moves or deletes an existing tag.
        self.assertNotRegex(self.text, r"--cleanup-tag|git push .*--force|git tag -f|git push --delete")
        self.assertTrue(re.search(r"already exists.*not overwriting", self.text))


if __name__ == "__main__":
    unittest.main()
