#!/usr/bin/env bash
set -euo pipefail
script=$(cd "$(dirname "$0")" && pwd)/check-ffi-inputs.sh
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cp -a "$1"/{lakefile.lean,sha2,keccak256} "$dir/"
bash "$script" "$dir"
reject() {
  if bash "$script" "$dir" > /dev/null 2>&1; then
    echo "Expected rejection of $1" >&2
    exit 1
  fi
  echo "Rejected $1"
}
cp "$dir/sha2/.git/index" "$dir/index"
printf 'broken' > "$dir/sha2/.git/index"
reject "failed git status"
mv "$dir/index" "$dir/sha2/.git/index"
mv "$dir/sha2" "$dir/hidden"
ln -s hidden "$dir/sha2"
reject "linked repository"
unlink "$dir/sha2"
mv "$dir/hidden" "$dir/sha2"
touch "$dir/sha2/unexpected"
reject "dirty nested repository"
rm "$dir/sha2/unexpected"
git -C "$dir/sha2" update-index --assume-unchanged sha-256.c
echo '/* modified */' >> "$dir/sha2/sha-256.c"
reject "modified C bytes with clean Git status"
cp "$1/sha2/sha-256.c" "$dir/sha2/sha-256.c"
git -C "$dir/keccak256" -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false commit --quiet --allow-empty -m 'wrong rev'
reject "wrong Keccak revision"

git init -q "$dir/fixture"
printf '{"packages": []}\ninvalid\n' > "$dir/fixture/lake-manifest.json"
git -C "$dir/fixture" add lake-manifest.json
git -C "$dir/fixture" -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false commit -qm fixture
if (cd "$dir/fixture" && bash "$(dirname "$script")/prepare-base.sh" HEAD "$dir/bad") > "$dir/output" 2>&1; then
  echo "Expected rejection of invalid base manifest" >&2
  exit 1
fi
grep -q 'invalid dependency pins' "$dir/output"
echo "Rejected invalid base manifest"

# A fresh baseline must have executable copies independent of the warm cache.
mkdir -p "$dir/base/scripts"
cp scripts/setup_solc_import.py "$dir/base/scripts/"
bash "$(dirname "$script")/prepare-compilers.sh" "$dir/base"
test ! -L "$dir/base/.lake/coverage/compilers"
for copy in "$dir/base"/.lake/solidity-import/solc-*; do
  [[ -x "$copy" && ! -L "$copy" ]]
  cmp ".lake/solidity-import/${copy##*/}" "$copy"
done

# Model a base that needs only one of HEAD's compilers. Block downloads
# so the negative case can only pass if the installer rejects the cache.
mkdir -p "$dir/older/scripts" "$dir/head/.lake/solidity-import"
cp scripts/setup_solc_import.py "$dir/older/scripts/installer.py"
cat > "$dir/older/scripts/setup_solc_import.py" <<'PYTHON'
import installer

def offline(*args, **kwargs):
    raise RuntimeError("offline fixture")

installer.urllib.request.urlopen = offline
installer.RELEASES = {"0.8.34": installer.RELEASES["0.8.34"]}
raise SystemExit(installer.main())
PYTHON
prepare="$(dirname "$script")/prepare-compilers.sh"
cp .lake/solidity-import/solc-0.8.34 "$dir/head/.lake/solidity-import/"
touch "$dir/head/.lake/solidity-import/solc-unregistered"
(cd "$dir/head" && bash "$prepare" "$dir/older")
[[ -x "$dir/older/.lake/solidity-import/solc-0.8.34" ]]
[[ ! -e "$dir/older/.lake/solidity-import/solc-unregistered" ]]
rm "$dir/older/.lake/solidity-import/solc-0.8.34"
echo corrupt > "$dir/head/.lake/solidity-import/solc-0.8.34"
if (cd "$dir/head" && bash "$prepare" "$dir/older") > "$dir/output" 2>&1; then
  echo "Accepted corrupt cached compiler" >&2
  exit 1
fi
grep -q "offline fixture" "$dir/output"
[[ ! -L "$dir/older/.lake/coverage/compilers" ]]
[[ ! -e "$dir/older/.lake/solidity-import/solc-0.8.34" ]]
echo "Rejected corrupt cached compiler"
