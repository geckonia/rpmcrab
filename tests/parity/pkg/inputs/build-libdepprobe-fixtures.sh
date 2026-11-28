#!/usr/bin/env bash
# Build the LibraryDependencyCheck partition-invariance fixture RPMs (issue #1627).
#
# libdepprobe + libdepprobe-devel come from one spec, so they share a
# SOURCERPM: the -devel subpackage ships the unversioned libdepprobe.so
# symlink whose versioned target only the sibling lib package ships,
# and the devel requires the sibling by name, which credits the link.
#
# Usage: bash tests/parity/pkg/inputs/build-libdepprobe-fixtures.sh
# Needs: podman (or PODMAN=/path/to/podman), an openSUSE container image
# Output: libdepprobe-1.0-1.noarch.rpm,
#         libdepprobe-devel-1.0-1.noarch.rpm,
#         libdepprobe-1.0-1.src.rpm (all in this directory)
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=build-fixtures-lib.sh
source "$here/build-fixtures-lib.sh"

SPEC=libdepprobe.spec
EXPECTED=(libdepprobe-1.0-1.noarch.rpm libdepprobe-devel-1.0-1.noarch.rpm libdepprobe-1.0-1.src.rpm)
EXTRA_SOURCES=()

build_fixtures
