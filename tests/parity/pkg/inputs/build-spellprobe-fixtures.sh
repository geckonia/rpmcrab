#!/usr/bin/env bash
# Build the TagsCheck spelling partition-invariance fixture RPMs (issue #1627).
#
# spellprobe + spellprobe-bin come from one spec, so they share a
# SOURCERPM: the Summary names the rpmcrab word, which the spelling
# dictionary flags. The -bin subpackage ships an executable program of
# that name, which credits the candidate; without it the candidate
# fires.
#
# Usage: bash tests/parity/pkg/inputs/build-spellprobe-fixtures.sh
# Needs: podman (or PODMAN=/path/to/podman), an openSUSE container image
# Output: spellprobe-1.0-1.noarch.rpm,
#         spellprobe-bin-1.0-1.noarch.rpm,
#         spellprobe-1.0-1.src.rpm (all in this directory)
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=build-fixtures-lib.sh
source "$here/build-fixtures-lib.sh"

SPEC=spellprobe.spec
EXPECTED=(spellprobe-1.0-1.noarch.rpm spellprobe-bin-1.0-1.noarch.rpm spellprobe-1.0-1.src.rpm)
EXTRA_SOURCES=()

build_fixtures
