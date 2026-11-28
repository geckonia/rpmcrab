#!/usr/bin/env bash
# Build the CMakeConfigCheck partition-invariance fixture RPMs (issue #1627).
#
# cmakeprobe + cmakeprobe-devel come from one spec, so they share a
# SOURCERPM: the -devel subpackage ships the CMake export file with two
# imported locations, one the sibling lib provides and one no package
# provides. The source RPM gates the verdict.
#
# Usage: bash tests/parity/pkg/inputs/build-cmakeprobe-fixtures.sh
# Needs: podman (or PODMAN=/path/to/podman), an openSUSE container image
# Output: cmakeprobe-1.0-1.noarch.rpm,
#         cmakeprobe-devel-1.0-1.noarch.rpm,
#         cmakeprobe-1.0-1.src.rpm (all in this directory)
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=build-fixtures-lib.sh
source "$here/build-fixtures-lib.sh"

SPEC=cmakeprobe.spec
EXPECTED=(cmakeprobe-1.0-1.noarch.rpm cmakeprobe-devel-1.0-1.noarch.rpm cmakeprobe-1.0-1.src.rpm)
EXTRA_SOURCES=()

build_fixtures
