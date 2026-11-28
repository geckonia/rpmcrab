#!/usr/bin/env bash
# Build the PythonCheck partition-invariance fixture RPMs (issue #1627).
#
# python3-pyprobe-consumer + python3-bar come from one spec, so they
# share a SOURCERPM: the consumer's dist-info declares a requirement on
# foo and the package Requires python3-bar, which no dist-info accounts
# for — a leftover candidate. Its code imports barmod, which nothing
# proves on its own; the provider's dist-info attributes the barmod
# module to the bar distribution, which suppresses the leftover.
#
# Usage: bash tests/parity/pkg/inputs/build-pyprobe-fixtures.sh
# Needs: podman (or PODMAN=/path/to/podman), an openSUSE container image
# Output: python3-pyprobe-consumer-1.0-1.noarch.rpm,
#         python3-bar-1.0-1.noarch.rpm,
#         python3-pyprobe-consumer-1.0-1.src.rpm (all in this directory)
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=build-fixtures-lib.sh
source "$here/build-fixtures-lib.sh"

SPEC=pyprobe.spec
EXPECTED=(python3-pyprobe-consumer-1.0-1.noarch.rpm python3-bar-1.0-1.noarch.rpm python3-pyprobe-consumer-1.0-1.src.rpm)
EXTRA_SOURCES=()

build_fixtures
