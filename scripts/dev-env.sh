#!/usr/bin/env bash
# Print the environment a librpm build needs, derived from pkg-config.
#
# librpm-sys and librpmbuild-sys never consult pkg-config, so on macOS
# (and any non-/usr rpm prefix) the build needs BINDGEN_EXTRA_CLANG_ARGS
# for the headers and LIBRARY_PATH for the libraries. Derive both from
# the rpm.pc pkg-config already knows instead of hard-coding the paths:
#
#   eval "$(bash scripts/dev-env.sh)"
#
# A no-op (no output, exit 0) when pkg-config is missing or rpm.pc is
# not found, so the same invocation is safe on hosts without rpm.
set -euo pipefail

if [[ $# -ne 0 ]]; then
  echo "usage: bash scripts/dev-env.sh" >&2
  exit 1
fi

if ! command -v pkg-config >/dev/null 2>&1; then
  echo "dev-env: pkg-config not found; librpm build variables not set" >&2
  exit 0
fi

if ! pkg-config --exists rpm; then
  echo "dev-env: pkg-config cannot find rpm.pc; librpm build variables not set" >&2
  exit 0
fi

# Escape \ " $ and ` so a value is taken literally when the caller evals
# the output; pkg-config values are paths and flags, which carry none of
# these, but eval is injection-adjacent and the cost is four substitutions.
escape() {
  local s=$1
  s=${s//\\/\\\\}
  s=${s//\"/\\\"}
  s=${s//\$/\\\$}
  s=${s//\`/\\\`}
  printf '%s' "$s"
}

# Capture each query before printing anything: a failing substitution
# inside printf's arguments would be masked by printf's own exit 0, and
# the script would print empty exports with exit 0. Fail with no stdout.
cflags=$(pkg-config --cflags rpm) || {
  echo "dev-env: pkg-config --cflags rpm failed; librpm build variables not set" >&2
  exit 1
}
libdir=$(pkg-config --variable=libdir rpm) || {
  echo "dev-env: pkg-config --variable=libdir rpm failed; librpm build variables not set" >&2
  exit 1
}

printf 'export BINDGEN_EXTRA_CLANG_ARGS="%s"\n' "$(escape "$cflags")"
# The ${LIBRARY_PATH...} expansion is literal here on purpose; the
# caller's shell expands it when it evals the output.
# shellcheck disable=SC2016
printf 'export LIBRARY_PATH="%s${LIBRARY_PATH:+:$LIBRARY_PATH}"\n' "$(escape "$libdir")"
