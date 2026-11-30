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
# (#1624). The match needs the call paren, and a bare mention in
# prose does not trip it: the `lint.rs` module doc states the rule by
# naming the call, and so does a comment in `config.rs`.
core_src="crates/rpmcrab-core/src"
if [[ ! -d "$core_src" || ! -r "$core_src" ]]; then
  echo "layering: cannot read $core_src" >&2
  exit 1
fi

# grep cannot tell "no files scanned" from "no match" (both exit 1),
# so collect the files first and fail closed on an empty tree, and on
# a listing error.
list_file="$(mktemp)" || exit 1
trap 'rm -f "$list_file"' EXIT
find_rc=0
find "$core_src" -name '*.rs' -type f -print0 > "$list_file" || find_rc=$?
if [[ $find_rc -ne 0 ]]; then
  echo "layering: error listing $core_src" >&2
  exit 1
fi
rs_files=()
while IFS= read -r -d '' f; do
  rs_files+=("$f")
done < "$list_file"
if [[ ${#rs_files[@]} -eq 0 ]]; then
  echo "layering: no .rs files under $core_src" >&2
  exit 1
fi

# Print a Rust source file with comments, string literals and char
# literals removed, one (possibly empty) line per input line, so line
# numbers survive. The old line-oriented filter only dropped lines
# starting with `//` or `*`: it missed `/*` openers, let trailing
# mentions and string literals trip the gate, and hid real code on
# lines starting with `*`. This pass tracks state instead: block
# comments nest in Rust, raw strings span lines, and a plain string
# ends at the line unless the line ends with an odd run of
# backslashes (a `\` line continuation). A `'` is a char literal
# only when it closes within one character (`'x'`, `'\n'`); anything
# else is a lifetime, and longer forms (`'\u{...}'`, multibyte
# chars) are left as code, which is harmless: their contents hold
# no comment or string delimiter.
strip_rust_source() {
  awk -v sq="'" '
    BEGIN { depth = 0; in_raw = 0; raw_hashes = 0; in_str = 0 }
    {
      line = $0
      out = ""
      i = 1
      n = length(line)
      while (i <= n) {
        c = substr(line, i, 1)
        nxt = (i < n) ? substr(line, i + 1, 1) : ""
        if (in_raw) {
          if (c == "\"") {
            h = 0
            j = i + 1
            while (j <= n && substr(line, j, 1) == "#") { h++; j++ }
            if (h == raw_hashes) { in_raw = 0; i = j; continue }
          }
          i++
          continue
        }
        if (in_str) {
          if (c == "\\") { i += 2; continue }
          if (c == "\"") { in_str = 0 }
          i++
          continue
        }
        if (depth > 0) {
          if (c == "/" && nxt == "*") { depth++; i += 2; continue }
          if (c == "*" && nxt == "/") { depth--; i += 2; continue }
          i++
          continue
        }
        if (c == "/" && nxt == "/") { break }
        if (c == "/" && nxt == "*") { depth = 1; i += 2; continue }
        if (c == "\"") { in_str = 1; i++; continue }
        if (c == "r") {
          h = 0
          j = i + 1
          while (j <= n && substr(line, j, 1) == "#") { h++; j++ }
          if (j <= n && substr(line, j, 1) == "\"") { in_raw = 1; raw_hashes = h; i = j + 1; continue }
        }
        if (c == sq) {
          c2 = (i + 1 <= n) ? substr(line, i + 1, 1) : ""
          c3 = (i + 2 <= n) ? substr(line, i + 2, 1) : ""
          c4 = (i + 3 <= n) ? substr(line, i + 3, 1) : ""
          if (c2 == "\\" && c3 != "" && c4 == sq) { i += 4; continue }
          if (c2 != "" && c2 != "\\" && c2 != sq && c3 == sq) { i += 3; continue }
        }
        out = out c
        i++
      }
      # A plain string ends at the line unless the line ends with an
      # odd run of backslashes: the last one escapes the newline and
      # the string continues. A blank line inside a continuation is
      # whitespace the continuation strips, so it continues too.
      # Anything else unterminated is invalid Rust; end the string
      # here so the next line is read as code.
      if (in_str && line !~ /^[[:space:]]*$/) {
        b = 0
        j = n
        while (j >= 1 && substr(line, j, 1) == "\\") { b++; j-- }
        if (b % 2 == 0) { in_str = 0 }
      }
      print out
    }
  ' "$1"
}

# The call itself can be spelled several ways: `process::exit(`,
# `std::process::exit(`, a leading `::`, and whitespace around the
# `::` and before the paren. A bare `process` at the end of another
# identifier (`myprocess::exit(`) is not the call, and neither is
# a `process` module that is not `std`'s (`foo::process::exit(`,
# `crate::process::exit(`, `x.process::exit(`): the guard excludes
# `:` and `.` before the match.
exit_qualified='(^|[^[:alnum:]_:.])(::[[:space:]]*)?(std[[:space:]]*::[[:space:]]*)?process[[:space:]]*::[[:space:]]*exit[[:space:]]*\('

exit_hits=""
for file in "${rs_files[@]}"; do
  if [[ ! -r "$file" ]]; then
    echo "layering: cannot read $file" >&2
    exit 1
  fi
  stripped=""
  strip_rc=0
  stripped="$(strip_rust_source "$file")" || strip_rc=$?
  if [[ $strip_rc -ne 0 ]]; then
    echo "layering: error reading $file" >&2
    exit 1
  fi

  file_hits=""
  file_rc=0
  file_hits="$(printf '%s\n' "$stripped" | grep -nE "$exit_qualified")" || file_rc=$?
  if [[ $file_rc -ne 0 && $file_rc -ne 1 ]]; then
    echo "layering: error scanning $file" >&2
    exit 1
  fi

  # A `use std::process::exit` (or an alias, a brace item, or a glob)
  # binds a bare name; calls to that name are the same violation
  # spelled without the path. The binding is read off the stripped
  # source, so a commented-out import binds nothing. Bindings are
  # file-scoped: a `use` inside a function body binds the name for
  # the whole file, as long as the `use` starts the line (after
# indentation); a `use` after `{` or `;` on the same line is not
# rustfmt output and is not bound. Two bindings for `exit` on one
# line bind only
  # one of them (the last alias wins); that shape has no reason to
  # occur in real code.
  bound_names=()
  bound_seen=""
  use_lines=""
  use_rc=0
  # A `use` can span lines (rustfmt wraps long brace lists), so join
  # each statement onto one logical line before reading the binding
  # off it; the joined text is only used for binding detection, so
  # line numbers do not matter here.
  use_lines="$(printf '%s\n' "$stripped" | awk '/^[[:space:]]*(pub.*[[:space:]])?use[[:space:]]/ { stmt=$0; while (stmt !~ /;/) { if ((getline nxt) <= 0) break; stmt=stmt " " nxt } print stmt }')" || use_rc=$?
  if [[ $use_rc -ne 0 && $use_rc -ne 1 ]]; then
    echo "layering: error scanning $file" >&2
    exit 1
  fi
  if [[ -n "$use_lines" ]]; then
    while IFS= read -r line; do
      bound=""
      if [[ $line =~ std[[:space:]]*::[[:space:]]*.*process[[:space:]]*::[[:space:]]*.*exit[[:space:]]+as[[:space:]]+([A-Za-z_][A-Za-z0-9_]*) ]]; then
        bound="${BASH_REMATCH[1]}"
      elif [[ $line =~ std[[:space:]]*::[[:space:]]*.*process[[:space:]]*::[[:space:]]*([{][^}]*exit|exit)([^[:alnum:]_]|$) ]]; then
        bound="exit"
      elif [[ $line =~ std[[:space:]]*::[[:space:]]*.*process[[:space:]]*::[[:space:]]*([{][^}]*[*]|[*])([^[:alnum:]_]|$) ]]; then
        bound="exit"
      fi
      if [[ -n "$bound" ]]; then
        case " $bound_seen " in
          *" $bound "*) ;;
          *) bound_names+=("$bound"); bound_seen+="$bound " ;;
        esac
      fi
    done <<< "$use_lines"
  fi
  if [[ ${#bound_names[@]} -gt 0 ]]; then
    for name in "${bound_names[@]}"; do
      # A bare name may also carry a path root (`::exit(`,
      # `crate::exit(`, `self::exit(`, `super::exit(`). A spaced
      # `foo :: exit(` also matches: the guard cannot see past the
      # space to the qualifier. That spelling is not rustfmt output,
      # and the gate stays conservative.
      name_raw=""
      name_rc=0
      name_raw="$(printf '%s\n' "$stripped" | grep -nE "(^|[^[:alnum:]_:.])((::|crate[[:space:]]*::|self[[:space:]]*::|super[[:space:]]*::)[[:space:]]*)?${name}[[:space:]]*\(")" || name_rc=$?
      if [[ $name_rc -ne 0 && $name_rc -ne 1 ]]; then
        echo "layering: error scanning $file" >&2
        exit 1
      fi
      # A definition line (`fn exit(`) is not a call: a method named
      # `exit` lives in another namespace and is legal alongside the
      # import. Filter it as its own step, so a failing search is
      # never masked by the filter. A line holding both a definition
      # and a call is dropped whole; rustfmt never writes one, so that
      # shape cannot occur in-tree.
      name_hits=""
      name_hits_rc=0
      if [[ -n "$name_raw" ]]; then
        name_hits="$(printf '%s\n' "$name_raw" | grep -vE "(^|[^[:alnum:]_])fn[[:space:]]+${name}[[:space:]]*\(")" || name_hits_rc=$?
        if [[ $name_hits_rc -ne 0 && $name_hits_rc -ne 1 ]]; then
          echo "layering: error scanning $file" >&2
          exit 1
        fi
      fi
      if [[ -n "$name_hits" ]]; then
        while IFS= read -r hit; do
          exit_hits+="$file:$hit"$'\n'
        done <<< "$name_hits"
      fi
    done
  fi

  if [[ -n "$file_hits" ]]; then
    while IFS= read -r hit; do
      exit_hits+="$file:$hit"$'\n'
    done <<< "$file_hits"
  fi
done

if [[ -n "$exit_hits" ]]; then
  printf '%s' "$exit_hits" >&2
  echo "layering violation: rpmcrab-core must not call process::exit" >&2
  exit 1
fi

echo "layering: ok"
