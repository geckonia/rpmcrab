#!/usr/bin/env bash
# Build the MenuXDGCheck partition-invariance fixture RPMs (issue #1627).
#
# menuprobe + menuprobe-app come from one spec, so they share a
# SOURCERPM: the -app subpackage ships two desktop files, one whose
# Exec binary and Icon the sibling package provides (under the hard
# Requires edge) and one whose binary and icon no package provides.
# The source RPM gates the verdict.
#
# Usage: bash tests/parity/pkg/inputs/build-menuprobe-fixtures.sh
# Needs: podman (or PODMAN=/path/to/podman), an openSUSE container image
# Output: menuprobe-1.0-1.noarch.rpm,
#         menuprobe-app-1.0-1.noarch.rpm,
#         menuprobe-1.0-1.src.rpm (all in this directory)
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=build-fixtures-lib.sh
source "$here/build-fixtures-lib.sh"

SPEC=menuprobe.spec
EXPECTED=(menuprobe-1.0-1.noarch.rpm menuprobe-app-1.0-1.noarch.rpm menuprobe-1.0-1.src.rpm)
EXTRA_SOURCES=()

build_fixtures
