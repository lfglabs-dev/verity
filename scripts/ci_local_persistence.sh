#!/usr/bin/env bash
set -euo pipefail

ARTIFACT_ROOT="${VERITY_CI_ARTIFACT_ROOT:-/srv/verity-ci-cache/artifacts}"
if [ -z "${VERITY_CI_ARTIFACT_ROOT:-}" ]; then
  if ! mkdir -p "$ARTIFACT_ROOT" 2>/dev/null || [ ! -w "$ARTIFACT_ROOT" ]; then
    ARTIFACT_ROOT="${RUNNER_TEMP:-/tmp}/verity-ci-cache/artifacts"
  fi
fi

# Cross-host artifact hub (installed by scripts/ci_artifact_hub.sh). Without it,
# an artifact produced on another runner host can only come from GitHub, which
# costs ~15 min per direction for the 3 GB compiler workspace.
HUB_ENV="${VERITY_CI_HUB_ENV:-/usr/local/lib/verity-ci/hub.env}"
if [ -r "$HUB_ENV" ]; then
  # shellcheck disable=SC1090
  . "$HUB_ENV"
fi

usage() {
  cat <<'EOF'
Usage:
  scripts/ci_local_persistence.sh mount    --root ROOT --key KEY --path PATH [--fallback-key KEY]
  scripts/ci_local_persistence.sh publish  --run-id ID --name NAME --path PATH
  scripts/ci_local_persistence.sh fetch    --run-id ID --name NAME [--timeout SECONDS]
  scripts/ci_local_persistence.sh cleanup  [--max-age-hours HOURS] [--cache-max-age-hours HOURS] [--tmp-max-age-hours HOURS]

Subcommands:
  mount    Symlink a persistent host-local directory into the workspace.
  publish  Copy a build artifact (file or directory) to the shared local store
           (plus the artifact hub, and cas.lean.ci for file payloads).
  fetch    Wait for a local artifact to become ready, then extract/copy it
           (hub, then cas.lean.ci, then the GitHub artifact as fallbacks;
           the last one needs VERITY_CI_ACTIONS_TOKEN).
  cleanup  Remove artifact directories older than a threshold.
EOF
}

sanitize_key() {
  local sanitized hash
  sanitized="$(printf '%s' "$1" | tr -cs 'A-Za-z0-9._-' '_')"
  if [ "${#sanitized}" -le 200 ]; then
    printf '%s' "$sanitized"
    return
  fi

  hash="$(printf '%s' "$1" | sha256sum | awk '{print $1}')"
  printf '%s-%s' "${sanitized:0:160}" "$hash"
}

# Lock file shared with ci_host_maintenance.sh for cache entry $1 (see
# entry_lock_path there). Kept outside every pruned tree.
entry_lock_path() {
  local tree
  tree="$(dirname "$1")"
  printf '%s/.locks/%s__%s.lock' "$(dirname "$tree")" "$(basename "$tree")" "$(basename "$1")"
}

# Take the lock of cache entry $1 in mode $2 (-x or -s), waiting at most
# MOUNT_LOCK_TIMEOUT seconds. The fd stays open in this shell (LOCK_FD) until
# the script exits; must not run in a subshell, or the lock is dropped at once.
lock_entry() {
  local lock
  lock="$(entry_lock_path "$1")"
  mkdir -p "$(dirname "$lock")"
  exec {LOCK_FD}>"$lock"
  if ! flock "$2" -w "${MOUNT_LOCK_TIMEOUT:-600}" "$LOCK_FD"; then
    echo "::error::timed out waiting for cache lock ${lock}" >&2
    exit 1
  fi
}

# Remote spec for hub path $1: an rsync-over-ssh target, or a plain directory
# when VERITY_CI_HUB_DIR is set (the hub host itself, and tests).
hub_spec() {
  if [ -n "${VERITY_CI_HUB_DIR:-}" ]; then
    printf '%s/%s' "$VERITY_CI_HUB_DIR" "$1"
  else
    printf '%s:%s' "$VERITY_CI_HUB_TARGET" "$1"
  fi
}

hub_enabled() {
  [ -n "${VERITY_CI_HUB_DIR:-}" ] || [ -n "${VERITY_CI_HUB_TARGET:-}" ]
}

hub_rsync() {
  if [ -n "${VERITY_CI_HUB_DIR:-}" ]; then
    rsync "$@"
  else
    rsync --timeout=300 -e "ssh -i '${VERITY_CI_HUB_KEY:?}' -o BatchMode=yes -o IdentitiesOnly=yes -o StrictHostKeyChecking=yes -o 'UserKnownHostsFile=${VERITY_CI_HUB_KNOWN_HOSTS:?}' -o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=4" "$@"
  fi
}

is_dir_empty() {
  local dir="$1"
  if [ ! -d "$dir" ]; then
    return 0
  fi
  ! find "$dir" -mindepth 1 -print -quit | grep -q .
}

# Cross-host fallback store: cas.lean.ci's artifact exchange. A file artifact
# (the ~10 MB zstd workspace tarballs) can also be pushed to / pulled from the
# CAS, so a consumer host with neither the local store nor hub access skips the
# ~20-minute GitHub actions/download-artifact fallback. Set
# VERITY_CI_CAS_ARTIFACTS=0 to disable entirely. Pull requests without a remote
# token cannot push (HTTP 403), so their run-scoped keys never exist: skip both.
cas_turbo_bin() {
  local turbo_bin="${TURBO_LEAN:-}"
  if [ -z "$turbo_bin" ] && command -v turbo-lean >/dev/null 2>&1; then
    turbo_bin="$(command -v turbo-lean)"
  fi
  printf '%s' "$turbo_bin"
}

cas_artifacts_enabled() {
  [ "${VERITY_CI_CAS_ARTIFACTS:-}" != "0" ] || return 1
  if [ "${GITHUB_EVENT_NAME:-}" = "pull_request" ] && [ -z "${TURBO_LEAN_REMOTE_TOKEN:-}" ]; then
    return 1
  fi
}

# Publish artifact NAME of RUN_ID to cas.lean.ci (file payload only; directory
# artifacts keep flowing through the local store and hub).
publish_to_cas() {
  local run_id="$1" name="$2" path="$3"
  cas_artifacts_enabled || return 0
  [ -f "$path" ] || return 0
  local turbo_bin
  turbo_bin="$(cas_turbo_bin)"
  [ -n "$turbo_bin" ] || return 0
  "$turbo_bin" cache artifact-push --help >/dev/null 2>&1 || return 0
  if "$turbo_bin" cache artifact-push --key "run-${run_id}-${name}" "$path" --keep 3; then
    echo "Pushed artifact '${name}' to cas.lean.ci"
  else
    echo "::warning::Could not push '${name}' to cas.lean.ci; consumers use the GitHub artifact"
  fi
  return 0
}

# Pull artifact NAME of RUN_ID from cas.lean.ci into the local store, landing
# the tarball at the exact place fetch_artifact consumes it
# ("${ARTIFACT_ROOT}/${run_id}/${name}/${name}.tar.zst", extracted from there
# into the caller's workspace). Returns nonzero on any miss or transport
# failure so the caller falls back to the GitHub artifact.
fetch_from_cas() {
  local run_id="$1" name="$2"
  cas_artifacts_enabled || return 1
  local turbo_bin
  turbo_bin="$(cas_turbo_bin)"
  [ -n "$turbo_bin" ] || return 1
  "$turbo_bin" cache artifact-pull --help >/dev/null 2>&1 || return 1
  local target_dir="${ARTIFACT_ROOT}/${run_id}/${name}"
  mkdir -p "$target_dir"
  if ! "$turbo_bin" cache artifact-pull --key "run-${run_id}-${name}" \
       --out "${target_dir}/${name}.tar.zst" >/dev/null 2>&1 \
     || [ ! -s "${target_dir}/${name}.tar.zst" ]; then
    rm -f "${target_dir}/${name}.tar.zst"
    # An empty directory would make the next consumer on this host wait for a
    # local producer that does not exist.
    rmdir "$target_dir" 2>/dev/null || true
    return 1
  fi
  touch "$target_dir/.ready"
  echo "Fetched artifact '${name}' from cas.lean.ci"
}

# Download artifact NAME of RUN_ID from GitHub into directory OUT over many
# connections. Returns nonzero without a token or on any failure, so the caller
# falls back to actions/download-artifact.
fetch_from_github() {
  local run_id="$1" name="$2" out="$3"
  [ -n "${VERITY_CI_ACTIONS_TOKEN:-}" ] || return 1
  python3 "$(dirname "${BASH_SOURCE[0]}")/ci_fetch_github_artifact.py" \
    --run-id "$run_id" --name "$name" --out "$out" || return 1
  touch "$out/.ready"
}

mount_persistent_dir() {
  local root="" key="" path="" fallback_key=""

  while [ "$#" -gt 0 ]; do
    case "$1" in
      --root)
        root="$2"
        shift 2
        ;;
      --key)
        key="$2"
        shift 2
        ;;
      --path)
        path="$2"
        shift 2
        ;;
      --fallback-key)
        fallback_key="$2"
        shift 2
        ;;
      *)
        echo "Unknown argument: $1" >&2
        usage >&2
        exit 1
        ;;
    esac
  done

  if [ -z "$root" ] || [ -z "$key" ] || [ -z "$path" ]; then
    usage >&2
    exit 1
  fi

  local primary_dir fallback_dir=""
  if ! mkdir -p "$root" 2>/dev/null || [ ! -w "$root" ]; then
    echo "::notice::Persistent cache root '${root}' is unavailable; using ephemeral runner directory"
    root="${RUNNER_TEMP:-/tmp}/verity-ci-cache/$(basename "$root")"
    mkdir -p "$root"
  fi
  primary_dir="${root}/$(sanitize_key "$key")"
  # Validate, lease (touch) and seed the entry under its exclusive lock, so
  # host maintenance can never delete it between its check and its rm.
  lock_entry "$primary_dir" -x
  mkdir -p "$primary_dir"

  if [ -n "$fallback_key" ]; then
    fallback_dir="${root}/$(sanitize_key "$fallback_key")"
  fi

  mkdir -p "$(dirname "$path")"
  rm -rf "$path"
  ln -s "$primary_dir" "$path"
  # Refresh the entry mtime on attach: host maintenance treats a recently
  # touched entry as in-use (MIN_ENTRY_AGE_HOURS) and will not delete the
  # cache out from under a running job.
  touch "$primary_dir"

  if ! is_dir_empty "$primary_dir"; then
    exit 0
  fi

  if [ -z "$fallback_dir" ] || [ "$fallback_dir" = "$primary_dir" ] || [ ! -d "$fallback_dir" ] || is_dir_empty "$fallback_dir"; then
    exit 0
  fi

  # Lease the fallback too, and hold it shared while copying from it. Seed into
  # a locked staging directory and rename it into place, so a cancelled or
  # ENOSPC copy can never leave a half-populated entry that later runs reuse.
  lock_entry "$fallback_dir" -s
  if [ -d "$fallback_dir" ]; then
    local staging="${primary_dir}.seeding"
    lock_entry "$staging" -x
    rm -rf "$staging"
    mkdir -p "$staging"
    touch "$fallback_dir"
    # Reflink on CoW filesystems (XFS reflink=1 on ashur): instant and no extra
    # space until the PR's build diverges; a plain copy elsewhere.
    cp -a --reflink=auto "$fallback_dir/." "$staging/"
    rmdir "$primary_dir"
    mv "$staging" "$primary_dir"
  fi
  # cp -a re-applies the fallback dir's (old) mtime onto the primary,
  # undoing the attach-time touch above — refresh it again so maintenance
  # still sees this entry as in-use.
  touch "$primary_dir"
}

publish_artifact() {
  local run_id="" name="" path=""

  while [ "$#" -gt 0 ]; do
    case "$1" in
      --run-id) run_id="$2"; shift 2 ;;
      --name)   name="$2";   shift 2 ;;
      --path)   path="$2";   shift 2 ;;
      *) echo "Unknown argument: $1" >&2; usage >&2; exit 1 ;;
    esac
  done

  if [ -z "$run_id" ] || [ -z "$name" ] || [ -z "$path" ]; then
    echo "publish requires --run-id, --name, and --path" >&2
    usage >&2
    exit 1
  fi

  local target_dir="${ARTIFACT_ROOT}/${run_id}/${name}"
  rm -rf "$target_dir"
  mkdir -p "$target_dir"

  if [ -f "$path" ]; then
    cp -f "$path" "$target_dir/$(basename "$path")"
  elif [ -d "$path" ]; then
    cp -a "$path/." "$target_dir/"
  else
    echo "::error::publish: path does not exist: $path"
    exit 1
  fi

  touch "$target_dir/.ready"
  echo "Published artifact '${name}' to ${target_dir}"

  # The hub host's local store is the hub: nothing to push.
  if hub_enabled && [ "${VERITY_CI_HUB_SELF:-}" != "1" ]; then
    # Payload first, .ready last: a consumer only trusts a complete artifact.
    # --delete-excluded drops a .ready left by an earlier attempt of this run
    # before the new payload lands.
    if hub_rsync -a --mkpath --delete-before --delete-excluded --exclude=.ready \
         "$target_dir/" "$(hub_spec "${run_id}/${name}/")" &&
       hub_rsync -a "$target_dir/.ready" "$(hub_spec "${run_id}/${name}/.ready")"; then
      echo "Published artifact '${name}' to the artifact hub"
      [ -n "${GITHUB_OUTPUT:-}" ] && echo "hub=true" >> "$GITHUB_OUTPUT"
    else
      echo "::warning::Could not publish '${name}' to the artifact hub; consumers on other hosts use the GitHub artifact"
      [ -n "${GITHUB_OUTPUT:-}" ] && echo "hub=false" >> "$GITHUB_OUTPUT"
    fi
  elif hub_enabled; then
    [ -n "${GITHUB_OUTPUT:-}" ] && echo "hub=true" >> "$GITHUB_OUTPUT"
  fi

  # Best-effort cross-host fallback (see fetch_from_cas): warning-only, so a
  # local publish never fails because the CAS is offline.
  publish_to_cas "$run_id" "$name" "$path"
  return 0
}

# Pull artifact NAME of RUN_ID from the hub into the local store. Serialized per
# artifact so parallel consumers on one host transfer it once.
fetch_from_hub() {
  local run_id="$1" name="$2"
  local target_dir="${ARTIFACT_ROOT}/${run_id}/${name}"
  hub_enabled && [ "${VERITY_CI_HUB_SELF:-}" != "1" ] || return 1
  # Locks live beside the store, not in it: artifact cleanup prunes ARTIFACT_ROOT.
  local lock_dir fd
  lock_dir="$(dirname "$ARTIFACT_ROOT")/.locks"
  mkdir -p "$lock_dir"
  exec {fd}>"${lock_dir}/hub__${run_id}__${name}.lock"
  flock -x -w 1800 "$fd" || return 1
  if [ ! -f "$target_dir/.ready" ]; then
    local staging="${target_dir}.hub-partial"
    rm -rf "$staging"
    mkdir -p "$staging"
    # The remote .ready is written last by the producer: no marker, no artifact.
    # rsync exits 23 when the marker is simply absent; anything else is a hub
    # transport failure, which is surfaced (the GitHub upload may have been
    # skipped because the hub publish had succeeded).
    local rc=0
    hub_rsync -a "$(hub_spec "${run_id}/${name}/.ready")" "$staging/.ready" || rc=$?
    if [ "$rc" -eq 0 ]; then
      hub_rsync -a --exclude=.ready "$(hub_spec "${run_id}/${name}/")" "$staging/" || rc=$?
    fi
    # A marker without payload (pruned or truncated on the hub) is not an artifact.
    if [ "$rc" -eq 0 ] && ! find "$staging" -mindepth 1 ! -name .ready -print -quit | grep -q .; then
      rc=23
    fi
    if [ "$rc" -ne 0 ] || ! { rm -rf "$target_dir" && mv "$staging" "$target_dir"; }; then
      rm -rf "$staging"
      exec {fd}>&-
      if [ "$rc" -ne 0 ] && [ "$rc" -ne 23 ]; then
        echo "::warning::Artifact hub unreachable (rsync exit ${rc}) while fetching '${name}'; using the GitHub artifact"
      fi
      return 1
    fi
  fi
  exec {fd}>&-
  echo "Fetched artifact '${name}' from the artifact hub"
}

fetch_artifact() {
  local run_id="" name="" timeout=60

  while [ "$#" -gt 0 ]; do
    case "$1" in
      --run-id)  run_id="$2";  shift 2 ;;
      --name)    name="$2";    shift 2 ;;
      --timeout) timeout="$2"; shift 2 ;;
      *) echo "Unknown argument: $1" >&2; usage >&2; exit 1 ;;
    esac
  done

  if [ -z "$run_id" ] || [ -z "$name" ]; then
    echo "fetch requires --run-id and --name" >&2
    usage >&2
    exit 1
  fi

  local source_dir="${ARTIFACT_ROOT}/${run_id}/${name}"
  local ready_marker="${source_dir}/.ready"

  # Consumers start only after their producer job finished, so an artifact
  # directory that does not exist here means the producer ran on another host:
  # waiting cannot help. Try the artifact hub, then cas.lean.ci, and only then
  # the GitHub artifact. That one goes to a temporary directory, not to the local
  # store: it would fill the disk of a persistent host.
  local github_dir=""
  if [ ! -d "$source_dir" ]; then
    if fetch_from_hub "$run_id" "$name" || fetch_from_cas "$run_id" "$name"; then
      :
    elif github_dir="${RUNNER_TEMP:-/tmp}/verity-ci-github-artifact/${run_id}/${name}" &&
         fetch_from_github "$run_id" "$name" "$github_dir"; then
      source_dir="$github_dir"
      ready_marker="${source_dir}/.ready"
    else
      echo "::notice::Local artifact '${name}' was published on another runner host; using the GitHub artifact"
      return 2
    fi
  fi

  local waited=0
  while [ ! -f "$ready_marker" ] && [ "$waited" -lt "$timeout" ]; do
    sleep 2
    waited=$((waited + 2))
  done

  if [ ! -f "$ready_marker" ]; then
    if ! fetch_from_cas "$run_id" "$name"; then
      echo "::warning::Local artifact '${name}' not ready after ${timeout}s; falling back to GitHub"
      return 2
    fi
  fi

  # Find tarball in the artifact directory (zstd-compressed workspace builds
  # compress ~300x: they are mostly redundant .olean/.ir data).
  local tarball=""
  for f in "$source_dir"/*.tar.zst "$source_dir"/*.tar; do
    if [ -f "$f" ]; then
      tarball="$f"
      break
    fi
  done

  if [ -n "$tarball" ]; then
    case "$tarball" in
      # --keep-directory-symlink: `.lake/build` and `.lake/packages` may be symlinks into
      # the persistent cache (`mount`); a plain extract replaces such a symlink with a real
      # directory, so the job's build never reaches the cache and the next run starts cold.
      # -P: GNU tar otherwise refuses to write through a symlink that leaves the extraction
      # tree ("Invalid cross-device link"). The tarballs are CI's own, with relative paths.
      *.zst) tar -P --keep-directory-symlink -I zstd -xf "$tarball" ;;
      *) tar -P --keep-directory-symlink -xf "$tarball" ;;
    esac
    echo "Restored artifact '${name}' from local tarball"
  else
    # Directory artifact: copy contents into a local directory named after the artifact
    mkdir -p "$name"
    cp -a "$source_dir/." "$name/"
    rm -f "$name/.ready"
    echo "Restored artifact '${name}' from local directory"
  fi
  if [ -n "$github_dir" ]; then
    rm -rf "$github_dir"
  fi
}

cleanup_artifacts() {
  local max_age_hours=24
  local cache_max_age_hours=168
  local tmp_max_age_hours=24

  while [ "$#" -gt 0 ]; do
    case "$1" in
      --max-age-hours) max_age_hours="$2"; shift 2 ;;
      --cache-max-age-hours) cache_max_age_hours="$2"; shift 2 ;;
      --tmp-max-age-hours) tmp_max_age_hours="$2"; shift 2 ;;
      *) echo "Unknown argument: $1" >&2; usage >&2; exit 1 ;;
    esac
  done

  local artifact_count=0
  if [ ! -d "$ARTIFACT_ROOT" ]; then
    mkdir -p "$ARTIFACT_ROOT"
  else
    while IFS= read -r -d '' dir; do
      rm -rf "$dir"
      artifact_count=$((artifact_count + 1))
    done < <(find "$ARTIFACT_ROOT" -maxdepth 1 -mindepth 1 -type d -mmin +"$((max_age_hours * 60))" -print0 2>/dev/null)
  fi

  if [ "$artifact_count" -gt 0 ]; then
    echo "Cleaned up ${artifact_count} stale artifact directories"
  fi

  local cache_count=0 lock fd
  # Never go below the attach lease (12h, longer than any job): an entry
  # touched by a running job must not be deleted, whatever the caller passes.
  if [ "$cache_max_age_hours" -lt 12 ]; then
    cache_max_age_hours=12
  fi
  for cache_root in \
    "$(dirname "$ARTIFACT_ROOT")/lake-build" \
    "$(dirname "$ARTIFACT_ROOT")/compiler-ccache"
  do
    [ -d "$cache_root" ] || continue
    while IFS= read -r -d '' dir; do
      # Same protocol as ci_host_maintenance.sh: skip entries whose lock is
      # held, and re-check the age under the lock before deleting.
      lock="$(entry_lock_path "$dir")"
      mkdir -p "$(dirname "$lock")"
      exec {fd}>"$lock"
      if flock -x -n "$fd" && [ -n "$(find "$dir" -maxdepth 0 -mmin +"$((cache_max_age_hours * 60))" 2>/dev/null)" ]; then
        rm -rf "$dir"
        cache_count=$((cache_count + 1))
      fi
      exec {fd}>&-
    done < <(find "$cache_root" -maxdepth 1 -mindepth 1 -type d -mmin +"$((cache_max_age_hours * 60))" -print0 2>/dev/null)
  done

  if [ "$cache_count" -gt 0 ]; then
    echo "Cleaned up ${cache_count} stale persistent cache directories"
  fi

  local tmp_count=0
  while IFS= read -r -d '' dir; do
    rm -rf "$dir"
    tmp_count=$((tmp_count + 1))
  done < <(find /tmp -maxdepth 1 -type d \( -name 'verity-main-test-*' -o -name 'foundryup-*' \) -mmin +"$((tmp_max_age_hours * 60))" -print0 2>/dev/null)

  if [ "$tmp_count" -gt 0 ]; then
    echo "Cleaned up ${tmp_count} stale temporary Verity test directories"
  fi
}

subcommand="${1:-}"
case "$subcommand" in
  mount)
    shift
    mount_persistent_dir "$@"
    ;;
  publish)
    shift
    publish_artifact "$@"
    ;;
  fetch)
    shift
    fetch_artifact "$@"
    ;;
  cleanup)
    shift
    cleanup_artifacts "$@"
    ;;
  *)
    usage >&2
    exit 1
    ;;
esac
