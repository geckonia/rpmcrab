#!/usr/bin/env bash
# Build the PkgConfigCheck partition-invariance fixture RPMs (issue #1627).
#
# pkgconfigprobe + pkgconfigprobe-devel come from one spec, so they share
# a SOURCERPM: the -devel subpackage ships two .pc files, one whose -l
# token the sibling library provides (libfoo.so) and one whose library
# only a versioned soname covers (libbar.so.1). The source RPM gates
# the verdict.
#
# Usage: bash tests/parity/pkg/inputs/build-pkgconfigprobe-fixtures.sh
# Needs: podman (or PODMAN=/path/to/podman), an openSUSE container image
# Output: pkgconfigprobe-1.0-1.noarch.rpm,
#         pkgconfigprobe-devel-1.0-1.noarch.rpm,
#         pkgconfigprobe-1.0-1.src.rpm (all in this directory)
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=build-fixtures-lib.sh
source "$here/build-fixtures-lib.sh"

SPEC=pkgconfigprobe.spec
EXPECTED=(pkgconfigprobe-1.0-1.noarch.rpm pkgconfigprobe-devel-1.0-1.noarch.rpm pkgconfigprobe-1.0-1.src.rpm)
EXTRA_SOURCES=()

build_fixtures
