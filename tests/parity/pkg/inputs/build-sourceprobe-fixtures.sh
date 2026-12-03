#!/usr/bin/env bash
# Build the SourceCheck partition-invariance fixture RPMs (issue #1627).
#
# sourceprobe + sourceprobe-false come from one spec, so they share a
# SOURCERPM: the source RPM carries a prebuilt binary as a source, and
# the main binary package ships the same bytes — that fires
# prebuilt-binary-shipped. The -false subpackage ships a different
# binary (the build container's /bin/false, copied in %install, not a
# source), whose bytes match no source in the run, so it stays quiet.
# The source is the pinned prebuilt-true blob committed beside the
# spec; the build script places it into SOURCES before rpmbuild runs.
# The shared body asserts the built payload still hashes to the
# blob: the blob is already stripped, so brp strip leaves it alone
# today, but a re-pinned unstripped blob would come out stripped and
# the firing arm would silently stop firing.
#
# Usage: bash tests/parity/pkg/inputs/build-sourceprobe-fixtures.sh
# Needs: podman (or PODMAN=/path/to/podman), an openSUSE container image
# Output: sourceprobe-1.0-1.noarch.rpm,
#         sourceprobe-false-1.0-1.noarch.rpm,
#         sourceprobe-1.0-1.src.rpm (all in this directory)
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=build-fixtures-lib.sh
source "$here/build-fixtures-lib.sh"

SPEC=sourceprobe.spec
EXPECTED=(sourceprobe-1.0-1.noarch.rpm sourceprobe-false-1.0-1.noarch.rpm sourceprobe-1.0-1.src.rpm)
EXTRA_SOURCES=(prebuilt-true)
PAYLOAD_ASSERTS=(usr/bin/sourceprobe-true:prebuilt-true)

build_fixtures
