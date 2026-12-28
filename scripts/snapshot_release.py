#!/usr/bin/env python3
"""Plan and package the daily Verity snapshot release (#3131).

Used by `.github/workflows/snapshot-release.yml`:

* ``plan``: choose the newest `main` commit whose "Verify proofs" run
  (`verify.yml`) finished with both required jobs (`checks`, `ci-gate`)
  successful. An explicit ``--sha`` must be on `main` and pass the same test:
  an unverified commit is never released. A commit that already carries a
  snapshot tag (``vYYYY.MM.DD`` or ``vYYYY.MM.DD.N``) is skipped, so reruns are
  no-ops; so is one older than an already released commit, so the latest release
  never moves backwards. The tag is ``vYYYY.MM.DD`` (UTC run date), or the first free
  ``.N`` suffix. The plan also records ``lean-toolchain`` at that commit and
  whether its Lake mappings exist on the public R2 read path
  (``https://verity.lfg.rs``); a missing or unreachable cache is reported, never
  fatal here (the workflow publishes it next, and that job must succeed).
* ``assets``: from the plan and the built ``verity-import-check`` archives,
  write ``lean-toolchain``, ``SHA256SUMS.txt``, ``latest.json`` and the
  release notes, with the cache status checked again (the plan ran before the
  cache was published).

Only read-only GitHub API calls are made here (``GITHUB_TOKEN`` is optional for
public reads). Creating the tag and release is left to the workflow.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import sys
import tomllib
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Iterable

ROOT = Path(__file__).resolve().parent.parent

VERIFY_WORKFLOW = "verify.yml"
REQUIRED_JOBS = ("checks", "ci-gate")
# The Lean proof build. It is path-filtered on push (skipped for docs-only
# commits, and `ci-gate` counts `skipped` as success), so a green docs-only run
# does not vouch for Lean code an earlier, failed or superseded run never built.
BUILD_JOB = "build"
DEFAULT_BRANCH = "main"
DEFAULT_MAX_COMMITS = 50
SNAPSHOT_TAG_RE = re.compile(r"^v(\d{4})\.(\d{2})\.(\d{2})(?:\.([1-9]\d*))?$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
ROOT_SCOPE_PREFIX = "lfglabs-dev/verity"
CORE_SCOPE_PREFIX = "lfglabs-dev/verity-core"
DEP_SCOPE_PREFIX = "lfglabs-dev/verity-deps"
DEFAULT_REVISION_ENDPOINT = "https://verity.lfg.rs/r0"


class PlanError(RuntimeError):
    """The requested snapshot cannot be released (fail closed)."""


# ---------------------------------------------------------------------------
# Pure selection logic (unit tested in scripts/test_snapshot_release.py)
# ---------------------------------------------------------------------------


def is_snapshot_tag(name: str) -> bool:
    match = SNAPSHOT_TAG_RE.match(name)
    if not match:
        return False
    year, month, day = (int(match.group(i)) for i in (1, 2, 3))
    try:
        dt.date(year, month, day)
    except ValueError:
        return False
    return True


def base_tag_for_date(day: dt.date) -> str:
    return f"v{day.year:04d}.{day.month:02d}.{day.day:02d}"


def next_snapshot_tag(day: dt.date, existing: Iterable[str]) -> str:
    """``vYYYY.MM.DD`` for ``day``, or the first free ``.N`` suffix (N >= 1)."""
    taken = set(existing)
    base = base_tag_for_date(day)
    if base not in taken:
        return base
    n = 1
    while f"{base}.{n}" in taken:
        n += 1
    return f"{base}.{n}"


def latest_run_by_sha(runs: Iterable[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Most recent `verify.yml` run per head SHA (by run id: ids grow with time).

    Only the latest run counts: an older green run does not vouch for a commit
    whose newer run failed.
    """
    latest: dict[str, dict[str, Any]] = {}
    for run in runs:
        sha = run.get("head_sha")
        if not isinstance(sha, str):
            continue
        current = latest.get(sha)
        if current is None or int(run.get("id", 0)) > int(current.get("id", 0)):
            latest[sha] = run
    return latest


def required_jobs_status(jobs: Iterable[dict[str, Any]]) -> tuple[bool, dict[str, str]]:
    """Whether every required job (`checks`, `ci-gate`) completed with success.

    The `build` conclusion is reported too (not required here): the selection
    rule in `select_verified_commit` uses it.

    ``skipped`` does not count: both jobs run on every push to `main`. When a
    job name appears more than once (reruns), the highest job id wins.
    """
    latest: dict[str, dict[str, Any]] = {}
    for job in jobs:
        name = job.get("name")
        if name not in REQUIRED_JOBS and name != BUILD_JOB:
            continue
        current = latest.get(name)
        if current is None or int(job.get("id", 0)) > int(current.get("id", 0)):
            latest[name] = job
    status: dict[str, str] = {}
    for name in (*REQUIRED_JOBS, BUILD_JOB):
        job = latest.get(name)
        if job is None:
            status[name] = "missing"
        elif job.get("status") != "completed":
            status[name] = str(job.get("status") or "unknown")
        else:
            status[name] = str(job.get("conclusion") or "unknown")
    return all(status[name] == "success" for name in REQUIRED_JOBS), status


@dataclass
class Candidate:
    sha: str
    verified: bool
    reason: str
    run_url: str = ""
    jobs: dict[str, str] = field(default_factory=dict)

    @property
    def built(self) -> bool:
        """This run itself built and checked the Lean proofs (`build` succeeded)."""
        return self.verified and self.jobs.get(BUILD_JOB) == "success"


def evaluate_commit(
    sha: str,
    runs_by_sha: dict[str, dict[str, Any]],
    fetch_jobs: Callable[[int], list[dict[str, Any]]],
) -> Candidate:
    run = runs_by_sha.get(sha)
    if run is None:
        return Candidate(sha, False, "no Verify proofs run on main for this commit")
    run_url = str(run.get("html_url", ""))
    if run.get("status") != "completed":
        return Candidate(sha, False, f"Verify proofs run is {run.get('status')}", run_url)
    ok, jobs = required_jobs_status(fetch_jobs(int(run["id"])))
    if not ok:
        detail = ", ".join(f"{k}={v}" for k, v in jobs.items())
        return Candidate(sha, False, f"required jobs not green ({detail})", run_url, jobs)
    return Candidate(sha, True, "checks and ci-gate succeeded", run_url, jobs)


def select_verified_commit(
    commit_shas: Iterable[str],
    runs_by_sha: dict[str, dict[str, Any]],
    fetch_jobs: Callable[[int], list[dict[str, Any]]],
    start: str | None = None,
) -> tuple[Candidate | None, list[Candidate]]:
    """Newest commit (from ``start``, if given) that is green AND build-verified.

    ``commit_shas`` is the branch history, newest first. A commit qualifies when its
    latest Verify run passed `checks` and `ci-gate` and either that run's `build`
    succeeded, or every older commit down to the nearest one whose run's `build`
    succeeded is green too. So a docs-only commit (build skipped) on top of a Lean
    commit whose run failed, was cancelled or never ran is never released. With
    ``start`` only that commit is eligible (explicit release).
    """
    shas = list(commit_shas)
    if start is not None:
        if start not in shas:
            return None, [Candidate(start, False, "commit is not within the scanned branch history")]
        shas = shas[shas.index(start):]
    cache: dict[str, Candidate] = {}
    considered: list[Candidate] = []

    def evaluate(sha: str) -> Candidate:
        if sha not in cache:
            cache[sha] = evaluate_commit(sha, runs_by_sha, fetch_jobs)
        return cache[sha]

    i = 0
    while i < len(shas):
        candidate = evaluate(shas[i])
        considered.append(candidate)
        if not candidate.verified:
            if start is not None:
                return None, considered
            i += 1
            continue
        if candidate.built:
            return candidate, considered
        # Walk older commits down to the nearest build-verified one; all must be green.
        j = i + 1
        blocker: Candidate | None = None
        while j < len(shas):
            older = evaluate(shas[j])
            if not older.verified:
                blocker = older
                break
            if older.built:
                break
            j += 1
        if blocker is None and j < len(shas):
            candidate.reason = (
                f"checks and ci-gate succeeded; build skipped, last Lean build {shas[j]} "
                "and every commit since are green"
            )
            return candidate, considered
        candidate.verified = False
        candidate.reason = (
            f"build skipped and older commit {blocker.sha} is not green ({blocker.reason})"
            if blocker is not None
            else "build skipped and no build-verified ancestor in the scanned history"
        )
        if start is not None:
            return None, considered
        # Every commit up to the blocker shares the same unverified gap.
        considered.extend(cache[s] for s in shas[i + 1 : j + 1] if s in cache)
        i = j + 1
    return None, considered


def first_parent_chain(commits: list[dict[str, Any]], limit: int) -> list[str]:
    """First-parent history (newest first) of the first listed commit.

    GitHub's commit listing includes commits merged in from PR branches, which
    never had a `main` push run; only `main`'s own first-parent commits count.
    """
    by_sha = {c["sha"]: c for c in commits if isinstance(c.get("sha"), str)}
    chain: list[str] = []
    sha = commits[0]["sha"] if commits else None
    while sha in by_sha and len(chain) < limit:
        chain.append(sha)
        parents = by_sha[sha].get("parents") or []
        sha = parents[0].get("sha") if parents else None
    return chain


def snapshot_tags_by_sha(tag_targets: dict[str, str]) -> dict[str, list[str]]:
    """Group snapshot tags (``tag -> commit sha``) by commit; other tags are ignored."""
    grouped: dict[str, list[str]] = {}
    for tag, sha in tag_targets.items():
        if is_snapshot_tag(tag):
            grouped.setdefault(sha, []).append(tag)
    for tags in grouped.values():
        tags.sort()
    return grouped


def toolchain_tag(toolchain_text: str) -> str:
    raw = toolchain_text.strip()
    if not raw:
        raise PlanError("lean-toolchain is empty")
    return raw.split(":", 1)[-1].strip()


def manifest_packages(manifest_text: str) -> list[tuple[str, str]]:
    manifest = json.loads(manifest_text)
    packages: list[tuple[str, str]] = []
    for pkg in manifest.get("packages", []):
        name, rev = pkg.get("name"), pkg.get("rev")
        if isinstance(name, str) and name and isinstance(rev, str) and rev:
            packages.append((name, rev))
    return packages


def revision_endpoint_from_config(config_text: str) -> str:
    """`revisionEndpoint` of the default service in `lake-cache.toml`."""
    data = tomllib.loads(config_text)
    cache = data.get("cache", {})
    default = cache.get("defaultService")
    for service in cache.get("service", []):
        if service.get("name") == default and service.get("revisionEndpoint"):
            return str(service["revisionEndpoint"]).rstrip("/")
    return DEFAULT_REVISION_ENDPOINT


def cache_mapping_urls(
    revision_endpoint: str, sha: str, tc_tag: str, packages: list[tuple[str, str]]
) -> list[tuple[str, str]]:
    """``(label, url)`` for the root mapping and every pinned dependency mapping.

    Same layout as `scripts/lake_cache_evmyul_mappings.py` (the fetcher) and
    `.github/workflows/lake-r2-cache.yml` (the publisher): root `verity`, the
    `packages/verity-core` subpackage (what `verity init --mode import` uses),
    then each pinned dependency.
    """
    endpoint = revision_endpoint.rstrip("/")
    urls = [
        ("verity", f"{endpoint}/{ROOT_SCOPE_PREFIX}/{tc_tag}/{sha}.jsonl"),
        ("verity-core", f"{endpoint}/{CORE_SCOPE_PREFIX}/{tc_tag}/{sha}.jsonl"),
    ]
    for name, rev in packages:
        urls.append((name, f"{endpoint}/{DEP_SCOPE_PREFIX}/{name}/{tc_tag}/{rev}.jsonl"))
    return urls


def summarize_cache(entries: list[dict[str, str]]) -> str:
    """``complete`` / ``partial`` / ``missing`` / ``unknown`` over all mappings."""
    states = {entry["status"] for entry in entries}
    if not entries or states == {"unknown"}:
        return "unknown"
    if states == {"present"}:
        return "complete"
    if "present" in states:
        return "partial"
    if "unknown" in states:
        return "unknown"
    return "missing"


# ---------------------------------------------------------------------------
# GitHub / HTTP access (read-only)
# ---------------------------------------------------------------------------


class GitHub:
    def __init__(self, repo: str, token: str | None = None, api: str = "https://api.github.com"):
        self.repo = repo
        self.token = token
        self.api = api.rstrip("/")

    def _request(self, path: str, params: dict[str, Any] | None = None, raw: bool = False) -> Any:
        url = f"{self.api}/repos/{self.repo}/{path.lstrip('/')}"
        if params:
            url += "?" + urllib.parse.urlencode(params)
        headers = {
            "Accept": "application/vnd.github.raw" if raw else "application/vnd.github+json",
            "User-Agent": "verity-snapshot-release",
            "X-GitHub-Api-Version": "2022-11-28",
        }
        if self.token:
            headers["Authorization"] = f"Bearer {self.token}"
        req = urllib.request.Request(url, headers=headers)
        with urllib.request.urlopen(req, timeout=60) as resp:
            body = resp.read()
        return body.decode("utf-8") if raw else json.loads(body)

    def get(self, path: str, params: dict[str, Any] | None = None) -> Any:
        return self._request(path, params)

    def get_optional(self, path: str, params: dict[str, Any] | None = None) -> Any | None:
        try:
            return self._request(path, params)
        except urllib.error.HTTPError as exc:
            if exc.code in (404, 422):
                return None
            raise

    def file_at(self, path: str, ref: str) -> str:
        return self._request(f"contents/{path}", {"ref": ref}, raw=True)

    def paginate(self, path: str, params: dict[str, Any], key: str | None, limit: int) -> list[Any]:
        items: list[Any] = []
        page = 1
        while len(items) < limit:
            data = self.get(path, {**params, "per_page": 100, "page": page})
            batch = data.get(key, []) if key else data
            items.extend(batch)
            if len(batch) < 100:
                break
            page += 1
        return items[:limit]

    # -- queries ----------------------------------------------------------

    def branch_commits(self, branch: str, limit: int) -> list[str]:
        # Fetch extra history: merged PR-branch commits are interleaved in the
        # listing but dropped by the first-parent walk.
        commits = self.paginate("commits", {"sha": branch}, None, limit * 4)
        return first_parent_chain(commits, limit)

    def resolve_commit(self, ref: str) -> str | None:
        data = self.get_optional(f"commits/{urllib.parse.quote(ref, safe='')}")
        return data["sha"] if data else None

    def on_branch(self, sha: str, branch: str) -> bool:
        data = self.get_optional(f"compare/{sha}...{urllib.parse.quote(branch, safe='')}")
        return bool(data) and data.get("status") in ("ahead", "identical")

    def verify_runs(self, branch: str, head_sha: str | None = None, limit: int = 300) -> list[dict]:
        params: dict[str, Any] = {"branch": branch}
        if head_sha:
            params["head_sha"] = head_sha
        runs = self.paginate(
            f"actions/workflows/{VERIFY_WORKFLOW}/runs", params, "workflow_runs", limit
        )
        # Push and manual runs on `main` only; never a PR run.
        return [r for r in runs if r.get("event") in ("push", "workflow_dispatch")]

    def run_jobs(self, run_id: int) -> list[dict[str, Any]]:
        return self.paginate(
            f"actions/runs/{run_id}/jobs", {"filter": "latest"}, "jobs", 500
        )

    def tag_targets(self) -> dict[str, str]:
        """Every ``v*`` tag mapped to the commit it points at (annotated tags dereferenced)."""
        refs = self.paginate("git/matching-refs/tags/v", {}, None, 10_000)
        targets: dict[str, str] = {}
        for ref in refs:
            name = ref["ref"].removeprefix("refs/tags/")
            obj = ref["object"]
            sha, kind = obj["sha"], obj["type"]
            depth = 0
            while kind == "tag" and depth < 5:
                tag = self.get(f"git/tags/{sha}")
                sha, kind = tag["object"]["sha"], tag["object"]["type"]
                depth += 1
            if kind == "commit":
                targets[name] = sha
        return targets


def http_status(url: str, timeout: int = 20) -> str:
    """``present`` (HTTP 200), ``missing`` (404/403) or ``unknown`` (anything else)."""
    req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": "verity-snapshot-release"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return "present" if resp.status == 200 else "unknown"
    except urllib.error.HTTPError as exc:
        return "missing" if exc.code in (403, 404) else "unknown"
    except (urllib.error.URLError, TimeoutError, OSError):
        return "unknown"


# ---------------------------------------------------------------------------
# Plan
# ---------------------------------------------------------------------------


def make_plan(
    gh: GitHub,
    *,
    branch: str = DEFAULT_BRANCH,
    sha: str = "",
    tag: str = "",
    today: dt.date,
    max_commits: int = DEFAULT_MAX_COMMITS,
    probe: Callable[[str], str] = http_status,
) -> dict[str, Any]:
    plan: dict[str, Any] = {"repo": gh.repo, "branch": branch, "skip": False}

    if sha:
        resolved = gh.resolve_commit(sha.strip())
        if not resolved:
            raise PlanError(f"commit {sha!r} not found")
        if not gh.on_branch(resolved, branch):
            raise PlanError(f"commit {resolved} is not on {branch}")
        commits = gh.branch_commits(branch, max_commits)
        runs = latest_run_by_sha(gh.verify_runs(branch))
        candidate, considered = select_verified_commit(commits, runs, gh.run_jobs, start=resolved)
        if candidate is None:
            raise PlanError(f"commit {resolved} is not verified: {considered[-1].reason}")
        plan["selection"] = "explicit"
    else:
        commits = gh.branch_commits(branch, max_commits)
        runs = latest_run_by_sha(gh.verify_runs(branch))
        candidate, considered = select_verified_commit(commits, runs, gh.run_jobs)
        if candidate is None:
            raise PlanError(
                f"no verified commit among the latest {len(commits)} commits of {branch}"
            )
        plan["selection"] = "latest-verified"

    plan["sha"] = candidate.sha
    plan["verify_run"] = candidate.run_url
    plan["required_jobs"] = candidate.jobs
    plan["considered"] = [
        {"sha": c.sha, "verified": c.verified, "reason": c.reason} for c in considered
    ]

    targets = gh.tag_targets()
    released = snapshot_tags_by_sha(targets)
    existing_for_sha = released.get(candidate.sha, [])
    # A released commit can stop being "verified" (its Verify run is re-run): the
    # newest verified commit is then an older one, which must not become the latest.
    newer_released = (
        []
        if sha
        else [(c, released[c]) for c in commits[: commits.index(candidate.sha)] if c in released]
    )
    if tag:
        if not is_snapshot_tag(tag):
            raise PlanError(f"tag {tag!r} is not of the form vYYYY.MM.DD or vYYYY.MM.DD.N")
        if tag in targets and targets[tag] != candidate.sha:
            raise PlanError(f"tag {tag} already exists on {targets[tag]}")
    if existing_for_sha:
        plan["skip"] = True
        plan["reason"] = f"{candidate.sha} is already tagged {', '.join(existing_for_sha)}"
        plan["tag"] = existing_for_sha[-1]
    elif newer_released:
        newer_sha, newer_tags = newer_released[0]
        plan["skip"] = True
        plan["reason"] = (
            f"{candidate.sha} is older than {newer_sha}, already tagged {', '.join(newer_tags)}"
        )
        plan["tag"] = newer_tags[-1]
    else:
        plan["tag"] = tag or next_snapshot_tag(today, targets)
        plan["reason"] = f"release {plan['tag']} at {candidate.sha}"

    toolchain_text = gh.file_at("lean-toolchain", candidate.sha)
    plan["toolchain"] = toolchain_text.strip()
    tc_tag = toolchain_tag(toolchain_text)
    try:
        packages = manifest_packages(gh.file_at("lake-manifest.json", candidate.sha))
        endpoint = revision_endpoint_from_config(gh.file_at("lake-cache.toml", candidate.sha))
    except (urllib.error.URLError, ValueError, tomllib.TOMLDecodeError) as exc:
        packages, endpoint = [], DEFAULT_REVISION_ENDPOINT
        plan["cache_error"] = f"could not read cache config at {candidate.sha}: {exc}"
    entries = [
        {"package": label, "url": url, "status": probe(url)}
        for label, url in cache_mapping_urls(endpoint, candidate.sha, tc_tag, packages)
    ]
    plan["cache"] = {
        "endpoint": endpoint,
        "scope": f"{ROOT_SCOPE_PREFIX}/{tc_tag}",
        "status": summarize_cache(entries),
        "mappings": entries,
    }
    return plan


def refresh_cache_status(plan: dict[str, Any], probe: Callable[[str], str]) -> None:
    """Probe the planned mappings again: the cache is published after the plan."""
    for entry in plan["cache"]["mappings"]:
        entry["status"] = probe(entry["url"])
    plan["cache"]["status"] = summarize_cache(plan["cache"]["mappings"])


def render_plan_summary(plan: dict[str, Any], dry_run: bool) -> str:
    lines = ["## Snapshot release plan" + (" (dry run)" if dry_run else ""), ""]
    if plan.get("skip"):
        lines.append(f"**Skip**: {plan['reason']}")
    else:
        lines.append(f"**Would release** `{plan['tag']}` at `{plan['sha']}`" if dry_run
                     else f"**Release** `{plan['tag']}` at `{plan['sha']}`")
    lines += [
        "",
        f"- Selection: {plan['selection']}",
        f"- Verify proofs run: {plan.get('verify_run') or 'n/a'}",
        f"- Required jobs: {', '.join(f'{k}={v}' for k, v in plan.get('required_jobs', {}).items())}",
        f"- Toolchain: `{plan['toolchain']}`",
        f"- R2 cache mappings: **{plan['cache']['status']}**",
        "",
        "| Package | Mapping |",
        "| --- | --- |",
    ]
    for entry in plan["cache"]["mappings"]:
        lines.append(f"| `{entry['package']}` | {entry['status']} |")
    skipped = [c for c in plan.get("considered", []) if not c["verified"]]
    if skipped:
        lines += ["", "Newer commits not released (not verified):", ""]
        lines += [f"- `{c['sha'][:12]}`: {c['reason']}" for c in skipped]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Assets
# ---------------------------------------------------------------------------


def read_binaries(dist: Path) -> list[dict[str, str]]:
    """Archives listed by their ``<archive>.sha256`` files (``<hash>  <name>``)."""
    binaries: list[dict[str, str]] = []
    for checksum in sorted(dist.glob("*.sha256")):
        parts = checksum.read_text(encoding="utf-8").split()
        if len(parts) < 2 or not re.fullmatch(r"[0-9a-f]{64}", parts[0]):
            raise PlanError(f"malformed checksum file {checksum.name}")
        name = Path(parts[1].lstrip("*")).name
        if not (dist / name).is_file():
            raise PlanError(f"{checksum.name} names missing archive {name}")
        match = re.fullmatch(r"verity-import-check-(.+)\.tar\.gz", name)
        binaries.append(
            {"name": name, "target": match.group(1) if match else "", "sha256": parts[0]}
        )
    if not binaries:
        raise PlanError(f"no verity-import-check archives in {dist}")
    return binaries


def build_latest_json(plan: dict[str, Any], binaries: list[dict[str, str]]) -> dict[str, Any]:
    repo, tag = plan["repo"], plan["tag"]
    download = f"https://github.com/{repo}/releases/download/{tag}"
    return {
        "schema": 1,
        "tag": tag,
        "sha": plan["sha"],
        "toolchain": plan["toolchain"],
        "verify_run": plan.get("verify_run", ""),
        "binaries": [{**b, "url": f"{download}/{b['name']}"} for b in binaries],
        "cache": {
            "endpoint": plan["cache"]["endpoint"],
            "scope": plan["cache"]["scope"],
            "status": plan["cache"]["status"],
            "mappings": {e["package"]: e["status"] for e in plan["cache"]["mappings"]},
        },
    }


def render_release_notes(plan: dict[str, Any], binaries: list[dict[str, str]]) -> str:
    repo, tag, sha = plan["repo"], plan["tag"], plan["sha"]
    cache = plan["cache"]
    status_line = {
        "complete": "all Lake mappings for this commit are on the public R2 cache.",
        "partial": "some Lake mappings are missing from the public R2 cache; "
        "`lake build` rebuilds the missing parts locally.",
        "missing": "no Lake mappings for this exact commit on the public R2 cache yet; "
        "`lake cache get` backtracks to the nearest cached commit, the rest builds locally.",
        "unknown": "the public R2 cache could not be checked when this release was made.",
    }[cache["status"]]
    lines = [
        f"Daily Verity snapshot of `main` at [`{sha}`](https://github.com/{repo}/commit/{sha}).",
        "",
        f"- Verified by Verify proofs ({', '.join(f'`{k}`={v}' for k, v in plan.get('required_jobs', {}).items())}): "
        f"{plan.get('verify_run') or 'n/a'}",
        f"- Lean toolchain: `{plan['toolchain']}` (asset `lean-toolchain`)",
        f"- R2 cache (`{cache['scope']}`): **{cache['status']}**, {status_line}",
        "",
        "### Pin this release",
        "",
        "```lean",
        f'require verity from git "https://github.com/{repo}.git" @ "{tag}"',
        "```",
        "",
        "Mathlib-free core only (`lakefile.toml`):",
        "",
        "```toml",
        "[[require]]",
        'name = "verity-core"',
        f'git = "https://github.com/{repo}.git"',
        f'rev = "{tag}"',
        'subDir = "packages/verity-core"',
        "```",
        "",
        "Use the same `lean-toolchain` as this release, then `lake update`.",
        "",
        "### `verity-import-check` binaries",
        "",
        "| Target | Archive | SHA-256 |",
        "| --- | --- | --- |",
    ]
    for b in binaries:
        lines.append(f"| {b['target']} | `{b['name']}` | `{b['sha256']}` |")
    lines += ["", "| Package | R2 mapping |", "| --- | --- |"]
    for entry in cache["mappings"]:
        lines.append(f"| `{entry['package']}` | {entry['status']} |")
    lines += [
        "",
        "`latest.json` (also at `releases/latest/download/latest.json`) carries the tag, SHA, "
        "toolchain, binaries and cache status in machine-readable form.",
    ]
    return "\n".join(lines) + "\n"


def write_assets(plan: dict[str, Any], dist: Path, out: Path) -> dict[str, Any]:
    if plan.get("skip"):
        raise PlanError(f"plan is a skip: {plan.get('reason')}")
    binaries = read_binaries(dist)
    out.mkdir(parents=True, exist_ok=True)
    for b in binaries:
        (out / b["name"]).write_bytes((dist / b["name"]).read_bytes())
    (out / "SHA256SUMS.txt").write_text(
        "".join(f"{b['sha256']}  {b['name']}\n" for b in binaries), encoding="utf-8"
    )
    (out / "lean-toolchain").write_text(plan["toolchain"] + "\n", encoding="utf-8")
    latest = build_latest_json(plan, binaries)
    (out / "latest.json").write_text(json.dumps(latest, indent=2) + "\n", encoding="utf-8")
    return latest


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _write_github_output(path: str, values: dict[str, str]) -> None:
    with open(path, "a", encoding="utf-8") as handle:
        for key, value in values.items():
            if "\n" in value:
                raise ValueError(f"multi-line output {key}")
            handle.write(f"{key}={value}\n")


def cmd_plan(args: argparse.Namespace) -> int:
    gh = GitHub(args.repo, os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN"))
    today = dt.date.fromisoformat(args.date) if args.date else dt.datetime.now(dt.timezone.utc).date()
    try:
        plan = make_plan(
            gh,
            branch=args.branch,
            sha=args.sha or "",
            tag=args.tag or "",
            today=today,
            max_commits=args.max_commits,
        )
    except PlanError as exc:
        print(f"::error::snapshot release: {exc}", file=sys.stderr)
        return 1
    Path(args.out).write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
    summary = render_plan_summary(plan, args.dry_run)
    print(summary)
    if args.summary:
        with open(args.summary, "a", encoding="utf-8") as handle:
            handle.write(summary)
    if args.github_output:
        _write_github_output(
            args.github_output,
            {
                "skip": "true" if plan["skip"] else "false",
                "sha": plan["sha"],
                "tag": plan["tag"],
                "cache_status": plan["cache"]["status"],
            },
        )
    return 0


def cmd_assets(args: argparse.Namespace) -> int:
    plan = json.loads(Path(args.plan).read_text(encoding="utf-8"))
    refresh_cache_status(plan, http_status)
    try:
        latest = write_assets(plan, Path(args.dist), Path(args.out))
    except PlanError as exc:
        print(f"::error::snapshot release: {exc}", file=sys.stderr)
        return 1
    binaries = latest["binaries"]
    Path(args.notes).write_text(render_release_notes(plan, binaries), encoding="utf-8")
    print(json.dumps(latest, indent=2))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)

    plan = sub.add_parser("plan", help="choose the commit and tag to release")
    plan.add_argument("--repo", required=True, help="owner/name")
    plan.add_argument("--branch", default=DEFAULT_BRANCH)
    plan.add_argument("--sha", default="", help="explicit commit (must be verified, on --branch and within its newest --max-commits first-parent commits)")
    plan.add_argument("--tag", default="", help="explicit tag (vYYYY.MM.DD[.N])")
    plan.add_argument("--date", default="", help="UTC date for the tag (default: today)")
    plan.add_argument("--max-commits", type=int, default=DEFAULT_MAX_COMMITS)
    plan.add_argument("--dry-run", action="store_true", help="only affects the summary wording")
    plan.add_argument("--out", default="snapshot-plan.json")
    plan.add_argument("--summary", default="", help="append the Markdown plan here")
    plan.add_argument("--github-output", default="")
    plan.set_defaults(func=cmd_plan)

    assets = sub.add_parser("assets", help="write release assets from a plan")
    assets.add_argument("--plan", required=True)
    assets.add_argument("--dist", required=True, help="directory with archives and .sha256 files")
    assets.add_argument("--out", required=True)
    assets.add_argument("--notes", required=True)
    assets.set_defaults(func=cmd_assets)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
