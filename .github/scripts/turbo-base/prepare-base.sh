#!/usr/bin/env bash
# Prepare native recipe inputs for the exact revision Turbo compares against.
# Run this after the main dependency build. The destination must be fresh.
set -euo pipefail
scripts_dir=$(cd "$(dirname "$0")" && pwd)
base=$(git rev-parse --verify "${1:?base ref}^{commit}")
dest=${2:?fresh absolute destination}
[[ "$dest" == /* && ! -e "$dest" ]]
git worktree add --quiet --detach "$dest" "$base"
packages="$dest/.lake/packages"
mkdir -p "$packages"
pins=$(jq -er '
  .packages | if type == "array" and length > 0 and
    all(.[]; .type == "git" and .subDir == null and (.name | test("^[A-Za-z0-9_-]+$"))
             and (.rev | test("^[0-9a-f]{40}$"))) and
    (map(.name) | unique | length) == length
  then .[] | [.name,.rev] | @tsv else error("invalid dependency pins") end
' "$dest/lake-manifest.json")
# The statement snapshot takes ignored inputs from this checkout. Let
# the base installer select and verify its own releases, even when HEAD
# has added or removed a compiler. Only verified copies survive setup.
bash "$scripts_dir/prepare-compilers.sh" "$dest"
while read -r name rev; do
  [[ "$name" =~ ^[A-Za-z0-9._-]+$ && "$name" != .* && "$rev" =~ ^[0-9a-f]{40}$ ]]
  src=".lake/packages/$name"
  current=$(git -C "$src" rev-parse HEAD)
  if [[ "$current" == "$rev" ]]; then
    cp -a --reflink=auto "$(realpath "$src")" "$packages/$name"
  elif [[ "$name" == evmyul ]]; then
    git init --quiet "$packages/evmyul"
    git -C "$packages/evmyul" remote add origin https://github.com/lfglabs-dev/EVMYulLean.git
    git -C "$packages/evmyul" fetch --quiet --depth 1 origin "$rev"
    git -C "$packages/evmyul" checkout --quiet --detach "$rev"
  else
    echo "Missing base checkout for $name@$rev" >&2
    exit 1
  fi
  test "$(git -C "$packages/$name" rev-parse HEAD)" = "$rev"
done <<< "$pins"
cd "$packages/evmyul"
fetch_c_input() {
  local dir=$1 repo=$2 rev=$3
  if [[ ! -d "$dir" ]]; then
    git init -q "$dir"
    git -C "$dir" fetch --quiet --depth 1 "https://github.com/$repo.git" "$rev"
    git -C "$dir" checkout --quiet --detach "$rev"
  fi
  test "$(git -C "$dir" rev-parse HEAD)" = "$rev"
}
fetch_c_input sha2 amosnier/sha-2 565f65009bdd98267361b17d50cddd7c9beb3e6c
recipe=$(cat lakefile.lean)
if [[ "$recipe" == *cloneKeccak256* ]]; then
  fetch_c_input keccak256 brainhub/SHA3IUF fc8504750a5c2174a1874094dd05e6a0d8797753
fi
bash "$scripts_dir/check-ffi-inputs.sh" "$packages/evmyul"
