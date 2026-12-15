#!/usr/bin/env bash
# Validate EVMYulLean's native sources before allowing Lake to use cached paths.
set -euo pipefail
cd "${1:?evmyul package directory}"
check_repo() {
  local dir=$1 rev=$2
  [[ -d "$dir" && ! -L "$dir" && -d "$dir/.git" && ! -L "$dir/.git" ]]
  test "$(realpath "$dir")" = "$(git -C "$dir" rev-parse --show-toplevel)"
  test "$(git -C "$dir" rev-parse HEAD)" = "$rev"
  local status
  status=$(git -C "$dir" status --porcelain --untracked-files=all)
  [[ -z "$status" ]]
}
check_repo sha2 565f65009bdd98267361b17d50cddd7c9beb3e6c
for f in sha2/sha-256.{c,h}; do [[ -f "$f" && ! -L "$f" ]]; done
sha256sum --check <<'HASH'
7a74437adc78576b8faff060f9573ba88a6da798914f45d263c75b149add3d27  sha2/sha-256.c
c2173d83813a0c29fcc3345ce489766efeadee6a52ca927ecd0f917a120df9fb  sha2/sha-256.h
HASH
recipe=$(cat lakefile.lean)
if [[ "$recipe" == *cloneKeccak256* ]]; then
  check_repo keccak256 fc8504750a5c2174a1874094dd05e6a0d8797753
  for f in keccak256/sha3.{c,h}; do [[ -f "$f" && ! -L "$f" ]]; done
  sha256sum --check <<'HASH'
9499df301d240fdd296fb53aae554d2615f875156e39174390dc0b7dd2a25fea  keccak256/sha3.c
ba0f5cb513018ae84959293f82a2f1b2c027457c6564e8e1b8397fa439bcce6c  keccak256/sha3.h
HASH
fi
