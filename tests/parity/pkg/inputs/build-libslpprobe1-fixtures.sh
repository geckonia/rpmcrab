#!/usr/bin/env bash
# Build the SharedLibraryPolicyCheck partition-invariance fixture RPMs (issue #1627).
#
# libslpprobe1 + libslpprobe-devel + libslpprobe1-devel come from one
# spec, so they share a SOURCERPM: the lib ships a versioned shared
# library, and the two -devel subpackages pair with it by name — one
# without a versioned require (fires) and one with a versioned require
# on the sibling (stays quiet).
#
# Usage: bash tests/parity/pkg/inputs/build-libslpprobe1-fixtures.sh
# Needs: podman (or PODMAN=/path/to/podman), an openSUSE container image
# Output: libslpprobe1-1.0-1.noarch.rpm,
#         libslpprobe-devel-1.0-1.noarch.rpm,
#         libslpprobe1-devel-1.0-1.noarch.rpm,
#         libslpprobe1-1.0-1.src.rpm (all in this directory)
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=build-fixtures-lib.sh
source "$here/build-fixtures-lib.sh"

SPEC=libslpprobe1.spec
EXPECTED=(libslpprobe1-1.0-1.noarch.rpm libslpprobe-devel-1.0-1.noarch.rpm libslpprobe1-devel-1.0-1.noarch.rpm libslpprobe1-1.0-1.src.rpm)
EXTRA_SOURCES=()

build_fixtures
