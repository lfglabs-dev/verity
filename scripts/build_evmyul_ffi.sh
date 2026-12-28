#!/usr/bin/env bash
# Zero-Lake builder for EVMYulLean's FFI static library.
#
# Compiles `.lake/packages/evmyul/.lake/build/lib/libleanffi.a` directly with the
# system C compiler (preferring `cc`/`clang`, matching `evmyul/lakefile.lean`'s
# `abbrev compiler := "cc"`; the Lean toolchain's clang is only a fallback) and
# llvm-ar/ar, without invoking `lake build evmyul/libleanffi`. Lake's build
# front-end resolves the whole EVMYulLean target graph before touching a single C
# file, which costs minutes on cold runners and deadlocks behind `lake update`
# on hydrated-from-manifest checkouts; the FFI target itself only needs three C
# sources and the toolchain's headers.
#
# Idempotent: exits 0 when `.lake/packages/evmyul` is absent (nothing to build)
# or the archive already exists and is non-empty (a restored cache or an earlier
# invocation built it). The external `sha2`, `keccak256` and `EthereumTests`
# dependencies of `evmyul/lakefile.lean` are fetched with the same idempotent
# shallow fetch as `.github/actions/setup-lean/action.yml`, so callers can keep
# their existing guards around this script.
set -euo pipefail

evmyul_dir=".lake/packages/evmyul"
lib_path="${evmyul_dir}/.lake/build/lib/libleanffi.a"

if [ ! -d "${evmyul_dir}" ]; then
  exit 0
fi
if [ -s "${lib_path}" ]; then
  exit 0
fi

# Idempotent shallow fetch of one pinned dependency (matches setup-lean's
# Ensure EVMYulLean FFI library step: an existing valid checkout is reused).
ensure_dep() {
  local dir="$1" url="$2" rev="$3"
  if git -C "${dir}" rev-parse --verify -q HEAD >/dev/null 2>&1; then
    return 0
  fi
  rm -rf "${dir}"
  git init -q "${dir}"
  git -C "${dir}" fetch --depth 1 "${url}" "${rev}"
  git -C "${dir}" checkout -q FETCH_HEAD
}

ensure_dep "${evmyul_dir}/sha2" \
  "https://github.com/amosnier/sha-2.git" \
  "565f65009bdd98267361b17d50cddd7c9beb3e6c"
# keccak256 is only referenced by some EVMYulLean revisions; fetch it when the
# package's lakefile names it (its C source drives the FFI archive contents).
if grep -q 'keccak256' "${evmyul_dir}/lakefile.lean" 2>/dev/null \
  || [ -d "${evmyul_dir}/keccak256" ]; then
  ensure_dep "${evmyul_dir}/keccak256" \
    "https://github.com/brainhub/SHA3IUF.git" \
    "fc8504750a5c2174a1874094dd05e6a0d8797753"
fi
if [ ! -e "${evmyul_dir}/EthereumTests" ]; then
  # EthereumTests feeds the package's own test executable, not the FFI C
  # sources: tolerate its absence (fork pointers, networkless runners) so the
  # archive build never fails on it.
  git -C "${evmyul_dir}" submodule update --init --depth 1 EthereumTests 2>/dev/null \
    || echo "::warning::EVMYulLean EthereumTests submodule unavailable; skipping (not needed for libleanffi)"
fi

lean_prefix="$(lean --print-prefix 2>/dev/null || true)"

# Prefer the system compiler (matching evmyul/lakefile.lean's
# `abbrev compiler := "cc"`): its default header search is intact, unlike the
# Lean toolchain's bundled clang on partially-provisioned CI runners.
cc_bin=""
for candidate in cc clang "${lean_prefix}/bin/clang"; do
  if [ -n "${candidate}" ] && command -v "${candidate}" >/dev/null 2>&1; then
    cc_bin="$(command -v "${candidate}")"
    break
  fi
done
if [ -z "${cc_bin}" ]; then
  echo "::error::No C compiler found (tried cc, clang, ${lean_prefix}/bin/clang)" >&2
  exit 1
fi

ar_bin=""
for candidate in "${lean_prefix}/bin/llvm-ar" llvm-ar ar; do
  if [ -n "${candidate}" ] && command -v "${candidate}" >/dev/null 2>&1; then
    ar_bin="$(command -v "${candidate}")"
    break
  fi
done
if [ -z "${ar_bin}" ]; then
  echo "::error::No archiver found (tried ${lean_prefix}/bin/llvm-ar, llvm-ar, ar)" >&2
  exit 1
fi

cd "${evmyul_dir}"
build_dir=".lake/build"
lib_dir="${build_dir}/lib"
mkdir -p "${build_dir}" "${lib_dir}"

cc_flags=(-c -O3 -fPIC)
# Mirror `leanc` (and scripts/lean_cc_ccache_clang.sh): whenever the Lean
# toolchain's bundled clang is used, put the toolchain's own clang headers on
# the include path, because its default resource-dir lookup can be broken in
# CI (`#include <stddef.h>` not found). The toolchain's top-level include/ is
# appended only when it carries the standard C headers itself.
if [ "${cc_bin}" = "${lean_prefix}/bin/clang" ] && [ -d "${lean_prefix}/include/clang" ]; then
  cc_flags+=(-isystem "${lean_prefix}/include/clang")
  if [ -f "${lean_prefix}/include/stddef.h" ] || [ -f "${lean_prefix}/include/stdint.h" ]; then
    cc_flags+=(-isystem "${lean_prefix}/include")
  fi
fi
objects=()

"${cc_bin}" "${cc_flags[@]}" -I sha2 sha2/sha-256.c -o "${build_dir}/sha-256.o"
objects+=("${build_dir}/sha-256.o")

if [ -f keccak256/sha3.c ]; then
  "${cc_bin}" "${cc_flags[@]}" -I keccak256 keccak256/sha3.c -o "${build_dir}/sha3.o"
  objects+=("${build_dir}/sha3.o")
fi

"${cc_bin}" "${cc_flags[@]}" -I "${lean_prefix}/include" -I sha2 -I keccak256 \
  EvmYul/FFI/ffi.c -o "${build_dir}/ffi.o"
objects+=("${build_dir}/ffi.o")

rm -f "${lib_dir}/libleanffi.a"
"${ar_bin}" rcs "${lib_dir}/libleanffi.a" "${objects[@]}"
echo "Built ${lib_path} with ${cc_bin} and ${ar_bin} (zero lake calls)"
