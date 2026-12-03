# shellcheck shell=bash
# Shared body for the partition-invariance fixture build scripts
# (issue #1627). Sourced, not executed: each per-fixture script sets
# SPEC, EXPECTED and EXTRA_SOURCES, then calls build_fixtures.
#
#   SPEC          the spec file in this directory, e.g. spellprobe.spec
#   EXPECTED      the RPM file names the build must produce
#   EXTRA_SOURCES files in this directory to copy into SOURCES before
#                 the build (sourceprobe: the pinned prebuilt-true blob)
#   PAYLOAD_ASSERTS payload-path:source-file pairs whose built payload
#                 must still hash to the source file (sourceprobe:
#                 the shipped /usr/bin/sourceprobe-true must stay
#                 byte-identical to the pinned blob)
#   PODMAN / IMAGE may be overridden from the environment, as before.
#
# The build runs in the container; the built RPMs are validated there
# (each expected file parses, binary RPMs share one SOURCERPM naming
# the source RPM, every RPM carries a non-empty payload, the built
# set is exactly EXPECTED, and each PAYLOAD_ASSERTS payload still
# hashes to its source file) and staged. Only then does the publish step
# move the staged files over the committed fixtures, so a failed build
# never touches them (issue #804); each file moves by rename, so no
# single file is ever partially written, but a mid-publish failure can
# still leave a mixed set — re-running the script restores consistency.
set -euo pipefail

if [ "${BASH_SOURCE[0]}" = "$0" ]; then
    echo "error: build-fixtures-lib.sh is sourced, not executed" >&2
    exit 1
fi

build_fixtures() {
    local here work podman_bin image build validate count name src asserts pair path sha
    here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
    # Inside $here so the stage and the destination share a filesystem
    # and the publish mv is a rename, not a copy: mktemp -d honors
    # TMPDIR, and /tmp is a separate filesystem on many machines.
    work="$(mktemp -d "$here/.build-fixtures-work.XXXXXX")"
    trap "rm -rf \"$work\"" EXIT
    mkdir -p "$work/rpmbuild"/{BUILD,RPMS,SOURCES,SPECS,SRPMS} "$work/stage"

    podman_bin="${PODMAN:-podman}"
    # Pinned by digest (issue #797): the fixture RPMs must rebuild with
    # the same shape; a floating tag would let a regenerated fixture
    # silently change as rpm's generators evolve. Refresh the digest
    # deliberately when the base image is meant to move.
    image="${IMAGE:-registry.opensuse.org/opensuse/tumbleweed@sha256:ee0a63a6ba0295ffbacb3110f7b95af2612d2a226980418cbeee48aeeb0a2815}"

    # Pin the spec to 640: the committed fixtures store it that way
    # and the partition guard pins the strange-permission finding on
    # it, but a plain cp leaves the mode umask-dependent (640 under
    # 027, 644 under 022), so a rebuild under another umask would
    # silently drop the finding.
    cp "$here/$SPEC" "$work/rpmbuild/SPECS/"
    chmod 640 "$work/rpmbuild/SPECS/$SPEC"
    # Extra sources keep the mode of the committed file (cp -p): the
    # prebuilt-true blob is committed 755, the mode of the /bin/true
    # it pins, and the same umask argument applies. That trusts the
    # checkout's exec bit; only the bytes are load-bearing for an
    # extra source (the payload digest is what the guard pins), so a
    # dropped exec bit is invisible to tests but harmless. The
    # ${array[@]+"${array[@]}"} form expands an empty EXTRA_SOURCES
    # to nothing under set -u even on bash 3.2 (the Mac's /bin/bash),
    # where "${EMPTY[@]}" is an unbound-variable error.
    for src in ${EXTRA_SOURCES[@]+"${EXTRA_SOURCES[@]}"}; do
        cp -p "$here/$src" "$work/rpmbuild/SOURCES/"
    done

    # Each PAYLOAD_ASSERTS pair names a payload path inside a built
    # RPM and the source file it must still hash to. The host hashes
    # the committed source; the container compares that digest
    # against the RPM header file digest of the built payload, so a
    # build step that rewrites the bytes (brp strip on a re-pinned
    # unstripped blob) fails the build instead of silently breaking
    # the finding the payload pins. The
    # ${array[@]+"${array[@]}"} form is the same bash 3.2 guard as
    # for EXTRA_SOURCES above.
    asserts=""
    for pair in ${PAYLOAD_ASSERTS[@]+"${PAYLOAD_ASSERTS[@]}"}; do
        path=${pair%%:*}
        src=${pair##*:}
        sha=$(sha256sum "$here/$src" | awk '{print $1}')
        asserts="$asserts $path:$sha"
    done
    asserts=${asserts# }

    # The validation runs in the container, where rpm can read the
    # built packages; EXPECTED travels as an environment variable so
    # the file names need no quoting through the podman call, and the
    # validate script sets -f (noglob) so the unquoted $EXPECTED split
    # cannot glob. The find uses -print -quit (one match is enough)
    # and its failure is checked, not masked by the command
    # substitution.
    validate='
set -euo pipefail
set -f
sourcerpm=""
for name in $EXPECTED; do
    if ! f=$(find /work/rpmbuild/RPMS /work/rpmbuild/SRPMS -name "$name" -print -quit); then
        echo "error: find failed for $name" >&2
        exit 1
    fi
    if [ -z "$f" ]; then
        echo "error: expected fixture $name was not built" >&2
        exit 1
    fi
    rpm -qp "$f" >/dev/null || { echo "error: $name is not a valid RPM" >&2; exit 1; }
    if [ "$(rpm -qpl "$f" | wc -l)" -eq 0 ]; then
        echo "error: $name has an empty payload" >&2
        exit 1
    fi
    case "$name" in
        *.src.rpm) ;;
        *)
            srpm=$(rpm -qp --queryformat "%{SOURCERPM}" "$f")
            if [ -z "$sourcerpm" ]; then
                sourcerpm="$srpm"
            elif [ "$sourcerpm" != "$srpm" ]; then
                echo "error: $name has SOURCERPM $srpm, expected $sourcerpm" >&2
                exit 1
            fi
            ;;
    esac
    cp "$f" /work/stage/
done
# A spec change that adds a subpackage must surface, not silently
# drop the extra RPM: the built set must be exactly EXPECTED. The
# loop above already fails on a missing expected file, so a count
# mismatch here means an extra.
built=$(find /work/rpmbuild/RPMS /work/rpmbuild/SRPMS -name "*.rpm" | wc -l)
built=${built// /}
wanted=$(echo $EXPECTED | wc -w)
wanted=${wanted// /}
if [ "$built" -ne "$wanted" ]; then
    echo "error: built $built RPMs, expected $wanted" >&2
    find /work/rpmbuild/RPMS /work/rpmbuild/SRPMS -name "*.rpm" >&2
    exit 1
fi
if [ -z "$sourcerpm" ] || [ ! -f "/work/rpmbuild/SRPMS/$sourcerpm" ]; then
    echo "error: no source RPM $sourcerpm was built" >&2
    exit 1
fi
# A pinned prebuilt blob is only a pin if the built payload still
# carries its bytes: the blob is already stripped, so brp strip is a
# no-op on it today, but a re-pinned unstripped blob would come out
# stripped and the firing arm would silently stop firing. Each
# PAYLOAD_ASSERTS entry names a payload path and the sha256 its
# source file hashes to; the digest comes from the RPM header, so no
# payload extraction is needed. FILEDIGESTALGO 8 is SHA256; any
# other algorithm fails loudly instead of comparing digests across
# algorithms. The find is the same checked -print -quit form as the
# loop above, over the expected binary RPMs only.
for pair in ${PAYLOAD_ASSERTS:-}; do
    path=${pair%%:*}
    want=${pair##*:}
    found=""
    for name in $EXPECTED; do
        case "$name" in
            *.src.rpm) continue ;;
        esac
        if ! f=$(find /work/rpmbuild/RPMS /work/rpmbuild/SRPMS -name "$name" -print -quit); then
            echo "error: find failed for $name" >&2
            exit 1
        fi
        if rpm -qpl "$f" | grep -Fxq "/$path"; then
            found="$f"
            break
        fi
    done
    if [ -z "$found" ]; then
        echo "error: no built RPM ships /$path" >&2
        exit 1
    fi
    got=$(rpm -qp --queryformat "[%{FILENAMES} %{FILEDIGESTALGO}:%{FILEDIGESTS}\n]" "$found" | awk -v want="/$path" '\''$1 == want {print $2}'\'')
    if [ "$got" != "8:$want" ]; then
        echo "error: payload /$path digest $got, expected 8:$want" >&2
        exit 1
    fi
done'

    build="zypper -n in -y rpm-build >/dev/null"
    build="$build && rpmbuild -ba --define \"_topdir /work/rpmbuild\" /work/rpmbuild/SPECS/$SPEC"
    build="$build && $validate"

    "$podman_bin" run --rm \
        -v "$work:/work:z" \
        -e "EXPECTED=${EXPECTED[*]}" \
        -e "PAYLOAD_ASSERTS=$asserts" \
        "$image" \
        bash -c "$build"

    # The staged files are the validated build; the count pins that
    # staging copied exactly the expected set before anything moves
    # over the committed fixtures.
    count=$(find "$work/stage" -type f | wc -l)
    count=${count// /}
    if [ "$count" -ne "${#EXPECTED[@]}" ]; then
        echo "error: staged $count RPMs, expected ${#EXPECTED[@]}" >&2
        exit 1
    fi
    for name in "${EXPECTED[@]}"; do
        mv "$work/stage/$name" "$here/$name"
    done
    echo "built: ${EXPECTED[*]}"
}
