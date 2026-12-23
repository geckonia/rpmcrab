#!/usr/bin/env bash
# Build the FileConflictsCheck partition-invariance fixture RPMs (issue #1627).
#
# conflictprobe + conflictprobe-devel come from one spec, so they share a
# SOURCERPM: both ship /usr/share/conflictprobe/shared.txt, the -devel
# subpackage with a differing mode. The source RPM gates the verdict.
#
# Usage: bash tests/parity/pkg/inputs/build-conflictprobe-fixtures.sh
# Needs: podman (or PODMAN=/path/to/podman), an openSUSE container image
# Output: conflictprobe-1.0-1.noarch.rpm,
#         conflictprobe-devel-1.0-1.noarch.rpm,
#         conflictprobe-1.0-1.src.rpm (all in this directory)
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=build-fixtures-lib.sh
source "$here/build-fixtures-lib.sh"

SPEC=conflictprobe.spec
EXPECTED=(conflictprobe-1.0-1.noarch.rpm conflictprobe-devel-1.0-1.noarch.rpm conflictprobe-1.0-1.src.rpm)
EXTRA_SOURCES=()

build_fixtures
