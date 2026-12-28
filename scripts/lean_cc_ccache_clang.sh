#!/usr/bin/env bash
set -euo pipefail

# Skip ccache for link invocations (ccache cannot cache them).
# Detect linking by checking if -c flag is absent — compilation passes
# always include -c, while link invocations never do.
is_compile=false
for arg in "$@"; do
  if [ "$arg" = "-c" ]; then
    is_compile=true
    break
  fi
done

lean_prefix="${LEAN_SYSROOT:-$(lean --print-prefix)}"
lean_clang="${lean_prefix}/bin/clang"

if $is_compile; then
  if command -v ccache >/dev/null 2>&1; then
    # Drop CCACHE_REMOTE_STORAGE: older ccache builds on Ubuntu 26.04
    # `lean.ci` runners fail with "unknown remote storage scheme: https"
    # when it is set, and local-only caching keeps behavior identical
    # across all runners.
    exec env -u CCACHE_REMOTE_STORAGE ccache \
      "$lean_clang" -isystem "$lean_prefix/include/clang" -B "$lean_prefix/bin" "$@"
  else
    exec "$lean_clang" -isystem "$lean_prefix/include/clang" -B "$lean_prefix/bin" "$@"
  fi
else
  # Use the compiler shipped with Lean: its libc++ ABI matches the distributed
  # Lean runtime archives, unlike an independently installed host clang.
  # Link against Lean's bundled glibc 2.28 sysroot stubs (just like `leanc`
  # without custom `LEAN_CC`) so binaries built on Ubuntu 26.04 `lean.ci`
  # runners do not pick up `GLIBC_2.43` symbol versions when executed on
  # Ubuntu 24.04 `build-medium` hosts.
  # Link libunwind statically so packaged binaries do not retain the builder's
  # absolute Lean prefix in DT_RUNPATH.
  glibc_args=()
  if [ -d "$lean_prefix/lib/glibc" ]; then
    glibc_args=(
      --sysroot "$lean_prefix"
      -L "$lean_prefix/lib/glibc"
      -lc -lc_nonshared -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared
      -Wl,--as-needed -Wl,-Bstatic -lgmp -lunwind -luv -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed
    )
  fi
  exec "$lean_clang" -B "$lean_prefix/bin" -fuse-ld=lld -L "$lean_prefix/lib" \
    "${glibc_args[@]}" "$@" "$lean_prefix/lib/libunwind.a"
fi
