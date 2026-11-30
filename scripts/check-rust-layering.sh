#!/usr/bin/env bash
# Architectural layering gate.
#
# The dependency direction is one-way: rpmcrab -> rpmcrab-core. rpmcrab-core
# must not depend on the binary crate or on any CLI concern (clap,
# tracing-subscriber), so that the renderer and every check are testable
# without a terminal. This script fails if a forbidden edge appears.
set -euo pipefail

core_manifest="crates/rpmcrab-core/Cargo.toml"

# Fail closed, not vacuous: a missing manifest makes grep exit 2,
# which the `if grep ... || grep ...` form reads as no-match, so the
# script would print "ok" with exit 0. Check the file first, and
# below treat any grep status other than match (0) or no-match (1)
# as a read error instead of passing vacuously.
if [[ ! -r "$core_manifest" ]]; then
  echo "layering: cannot read $core_manifest" >&2
  exit 1
fi

# A forbidden dependency can also be spelled as a dotted key
# (`clap.workspace = true`) or as a dependency-table header
# (`[dependencies.clap]`, `[dev-dependencies.clap]`, or a target-qualified
# `[target.<triple>.dependencies.clap]`): both are valid Cargo syntax
# the plain `name =` form misses. TOML allows whitespace around the dot
# (`[dependencies . clap]`), so the table pattern tolerates it, and a
# dependency can be renamed (`alias = { package = "clap", ... }` or a
# `[dependencies.alias]` table with a `package = "clap"` line), so a
# `package =` line naming a forbidden crate fails too; a `package =` line
# in a comment is not a dependency, so comment lines are filtered from
# that grep only.
#
# The patterns use the POSIX `[[:space:]]` class, not `\s`: the script
# runs under BSD grep on macOS as well as GNU grep, and `\s` is a GNU
# extension.
forbidden_name='clap|clap_complete|clap_mangen|tracing-subscriber|rpmcrab'
forbidden_key='^[[:space:]]*('"$forbidden_name"')([[:space:]]*\.[^=]*)?[[:space:]]*='
forbidden_table='^[[:space:]]*\[[^]]*dependencies[[:space:]]*\.[[:space:]]*('"$forbidden_name"')[[:space:]]*\]'
forbidden_package="(^|[{,])[[:space:]]*package[[:space:]]*=[[:space:]]*[\"']($forbidden_name)[\"']"

# Each grep runs in an `||` list so its exit status can be captured
# without `set -e` aborting on the no-match (1) case: 0 is a violation,
# 1 is a clean manifest, anything else is a read error and fails loud
# like a missing manifest instead of passing vacuously. The greps write
# to variables, not to the terminal, so a violation prints its own
# file:line hits below instead of dropping them.
key_out=""
key_rc=0
key_out="$(grep -nHE "$forbidden_key" "$core_manifest")" || key_rc=$?
table_out=""
table_rc=0
table_out="$(grep -nHE "$forbidden_table" "$core_manifest")" || table_rc=$?
package_out=""
package_rc=0
package_out="$(grep -nHE "$forbidden_package" "$core_manifest")" || package_rc=$?
if [[ $key_rc -ne 0 && $key_rc -ne 1 ]] || [[ $table_rc -ne 0 && $table_rc -ne 1 ]] || [[ $package_rc -ne 0 && $package_rc -ne 1 ]]; then
  echo "layering: error reading $core_manifest" >&2
  exit 1
fi
# A `package =` line in a comment is not a dependency, so comment lines
# are filtered from that grep only. The filter runs as its own step, not
# as a pipeline stage: a pipeline's status is its last command's, so a
# failing first grep would be masked by the filter's no-match.
package_hits=""
package_hits_rc=0
if [[ -n "$package_out" ]]; then
  package_hits="$(printf '%s\n' "$package_out" | grep -vE '^[^:]+:[0-9]+:[[:space:]]*#')" || package_hits_rc=$?
  if [[ $package_hits_rc -ne 0 && $package_hits_rc -ne 1 ]]; then
    echo "layering: error reading $core_manifest" >&2
    exit 1
  fi
fi
if [[ -n "$key_out" || -n "$table_out" || -n "$package_hits" ]]; then
  [[ -n "$key_out" ]] && printf '%s\n' "$key_out" >&2
  [[ -n "$table_out" ]] && printf '%s\n' "$table_out" >&2
  [[ -n "$package_hits" ]] && printf '%s\n' "$package_hits" >&2
  echo "layering violation: rpmcrab-core must not depend on CLI concerns or the binary crate" >&2
  exit 1
fi

# Core must not terminate the process either: the exit-code mapping
# lives in the binary (`docs/DESIGN.md` §7.1), so a `process::exit`
# call under `crates/rpmcrab-core/src` is a layering violation
# (#1624). The match needs the call paren, and comment-only lines
# are filtered first -- the `lint.rs` module doc states the rule by
# naming the call -- so a bare mention in prose does not trip it.
core_src="crates/rpmcrab-core/src"
if [[ ! -d "$core_src" || ! -r "$core_src" ]]; then
  echo "layering: cannot read $core_src" >&2
  exit 1
fi
exit_out=""
exit_rc=0
exit_out="$(grep -rnE 'process::exit[[:space:]]*\(' "$core_src" --include='*.rs' 2>&1)" || exit_rc=$?
if [[ $exit_rc -eq 2 ]]; then
  echo "layering: error reading $core_src" >&2
  exit 1
fi
exit_hits="$(printf '%s\n' "$exit_out" | grep -vE '^[^:]+:[0-9]+:[[:space:]]*(//|\*)' || true)"
if [[ -n "$exit_hits" ]]; then
  echo "layering violation: rpmcrab-core must not call process::exit" >&2
  exit 1
fi

echo "layering: ok"
