#!/usr/bin/env python3
"""Fail-closed tests for scripts/sync-upstream-whitelists.py.

Each test guards a failure mode from the #417 reviews: the blocklist-
bypassing regexes, silent upstream deletions, and the PROVENANCE pin
handling; the digest-adjudication tests guard the #760 mechanism that
keeps Factory-adjudicated records stable across syncs. Removing the loud
failure makes the test fail.

Run:  python3 scripts/test_sync_upstream_whitelists.py
"""

import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def _load(name, filename):
    spec = importlib.util.spec_from_file_location(
        name, os.path.join(HERE, filename))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


sync = _load("sync_whitelists", "sync-upstream-whitelists.py")
gen = _load("gen_distro_configs", "generate-distro-configs.py")

_MANAGED, _BY_FLAVOR = sync._load_generator_sets()
sync.WHITELIST_FILES = _MANAGED


SURVIVOR = '[[FileDigestGroup]]\npackage = "kept"\npath = "/y"\n'

LXD = (
    '[[FileDigestGroup]]\n'
    'package = "lxd"\n'
    'type = "sysctl"\n'
    '[FileDigestGroup.digests]\n'
    'path = "/usr/lib/sysctl.d/60-lxd.conf"\n'
)

SYSCTL_HEADER = "# sysctl whitelist\n\n"


def test_sync_sets_match_generator():
    """The sync tool must track the generator's sets, never hand-copy them."""
    assert set(sync.WHITELIST_FILES) == set(gen.SYNC_MANAGED_FILES)
    assert set(sync.WHITELIST_FILES) == set(_MANAGED)


def test_lxd_dropped_for_opensuse():
    """lxd is gone from Factory: the sync drops its stanza."""
    local = SYSCTL_HEADER + LXD
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, SYSCTL_HEADER + SURVIVOR, {"lxd"})
    assert changed
    assert "lxd" not in new
    assert removed == ["[[FileDigestGroup]] for lxd"]
    assert updated == []
    # A local-only stanza surfacing as a removal is not a blocklist skip.
    assert skipped == []


def test_partial_blocklist_stanza_kept():
    """A stanza is dropped only when ALL its packages are blocklisted."""
    stanza = (
        '[[FileDigestGroup]]\n'
        'packages = ["live-pkg", "snapd"]\n'
        'path = "/x"\n'
    )
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        SYSCTL_HEADER, SYSCTL_HEADER + stanza, {"snapd"})
    assert changed
    assert added == 1
    assert '"live-pkg"' in new
    assert skipped == []


def test_all_blocklisted_stanza_dropped_reports_only_blocklisted():
    stanza = (
        '[[FileDigestGroup]]\n'
        'packages = ["snapd", "lxd"]\n'
        'path = "/x"\n'
    )
    # Upstream-only blocklisted stanza: skipped, never (re)introduced.
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        SYSCTL_HEADER, SYSCTL_HEADER + stanza, {"snapd", "lxd"})
    assert not changed
    assert sorted(skipped) == ["lxd", "snapd"]
    # Local-only blocklisted stanza: a removal, not a skip.
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        SYSCTL_HEADER + stanza, SYSCTL_HEADER + SURVIVOR, {"snapd", "lxd"})
    assert changed
    assert removed == ["[[FileDigestGroup]] for snapd, lxd"]
    assert updated == []
    assert skipped == []


TXNUPD = (
    '[[FileDigestGroup]]\n'
    'package  = "txnupd-maintenance-tools"\n'
    'note     = "forwards signals from transactional-update to a session D-Bus daemon"\n'
    'bug      = "bsc#1268577"\n'
    'type     = "dbus"\n'
    '[[FileDigestGroup.digests]]\n'
    'path     = "/usr/share/dbus-1/system.d/org.opensuse.tukit.Updated.conf"\n'
    'digester = "xml"\n'
    'hash     = "abf27e413feacafdb95e5b48ae2d75f501d506feb6a0a46a96fab338bde1fd13"\n'
)


def test_blocklisted_stanza_with_upstream_twin_kept():
    """A blocklisted stanza present upstream is left alone, not removed.

    Regression: the sync skipped the upstream twin as blocklisted and
    then reported the local record as gone upstream, deleting it
    (txnupd-maintenance-tools, #1620 reverted #1619).
    """
    local = SYSCTL_HEADER + TXNUPD + SURVIVOR
    upstream = SYSCTL_HEADER + TXNUPD + SURVIVOR
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert not changed
    assert new is None
    assert added == 0
    assert updated == []
    assert removed == []
    assert skipped == ["txnupd-maintenance-tools"]


def test_blocklisted_stanza_kept_at_upstream_twin_position():
    """A kept stanza follows its upstream twin's position, not its local one."""
    gone = '[[FileDigestGroup]]\npackage = "gone"\npath = "/y"\n'
    added_stanza = '[[FileDigestGroup]]\npackage = "new"\npath = "/z"\n'
    # Twin is last locally but first upstream: the kept record follows
    # the twin, so it comes first in the output.
    local = SYSCTL_HEADER + SURVIVOR + TXNUPD + gone
    upstream = SYSCTL_HEADER + TXNUPD + SURVIVOR + added_stanza
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert changed
    assert added == 1
    assert removed == ["[[FileDigestGroup]] for gone"]
    assert updated == []
    assert skipped == ["txnupd-maintenance-tools"]
    assert '"txnupd-maintenance-tools"' in new
    assert new.index('"txnupd-maintenance-tools"') < new.index('"kept"')
    assert new.index('"kept"') < new.index('"new"')


def test_blocklisted_stanza_changed_upstream_kept_verbatim():
    """A blocklisted stanza never takes upstream content, even on change."""
    digest = "abf27e413feacafdb95e5b48ae2d75f501d506feb6a0a46a96fab338bde1fd13"
    old = TXNUPD.replace(digest, "A" * 64)
    new_stanza = TXNUPD.replace(digest, "B" * 64)
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        SYSCTL_HEADER + old, SYSCTL_HEADER + new_stanza,
        {"txnupd-maintenance-tools"})
    assert not changed
    assert new is None
    assert added == 0
    assert updated == []
    assert removed == []
    assert skipped == ["txnupd-maintenance-tools"]


def test_blocklisted_stanza_kept_between_updated_neighbours():
    """Updated neighbours on both sides must not displace a kept stanza."""
    u_old = '[[G]]\npackage = "uuu"\nhash = "AAAA"\n'
    u_new = '[[G]]\npackage = "uuu"\nhash = "BBBB"\n'
    v_old = '[[G]]\npackage = "vvv"\nhash = "CCCC"\n'
    v_new = '[[G]]\npackage = "vvv"\nhash = "DDDD"\n'
    local = SYSCTL_HEADER + u_old + TXNUPD + v_old
    upstream = SYSCTL_HEADER + u_new + TXNUPD + v_new
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert changed
    assert added == 0
    assert removed == []
    assert updated == ["[[G]] for uuu (content updated)",
                       "[[G]] for vvv (content updated)"]
    assert skipped == ["txnupd-maintenance-tools"]
    assert (new.index('"uuu"') < new.index('"txnupd-maintenance-tools"')
            < new.index('"vvv"'))


def test_blocklisted_twin_package_order_irrelevant():
    """A twin listing the same package set in another order is the same stanza."""
    stanza = ('[[FileDigestGroup]]\npackages = ["snapd", "lxd"]\npath = "/x"\n')
    swapped = ('[[FileDigestGroup]]\npackages = ["lxd", "snapd"]\npath = "/x"\n')
    for local_stanza, upstream_stanza in ((stanza, stanza), (stanza, swapped)):
        changed, new, added, updated, removed, skipped = sync.plan_merge(
            SYSCTL_HEADER + local_stanza, SYSCTL_HEADER + upstream_stanza,
            {"snapd", "lxd"})
        assert not changed
        assert new is None
        assert added == 0
        assert updated == []
        assert removed == []
        assert sorted(skipped) == ["lxd", "snapd"]


def test_two_blocklisted_stanzas_with_upstream_twins_kept():
    """Multiple kept stanzas follow their upstream twins' order."""
    a = '[[FileDigestGroup]]\npackage = "snapd"\npath = "/x"\n'
    b = '[[FileDigestGroup]]\npackage = "lxd"\npath = "/y"\n'
    local = SYSCTL_HEADER + a + SURVIVOR + b
    upstream = SYSCTL_HEADER + a + SURVIVOR + b
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"snapd", "lxd"})
    assert not changed
    assert new is None
    assert removed == []
    assert updated == []
    assert skipped == ["snapd", "lxd"]
    # On rewrite with swapped upstream order, the kept records follow
    # their twins, not their local order.
    new_stanza = '[[FileDigestGroup]]\npackage = "new"\npath = "/z"\n'
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        SYSCTL_HEADER + a + b, SYSCTL_HEADER + b + a + new_stanza,
        {"snapd", "lxd"})
    assert changed
    assert added == 1
    assert removed == []
    assert updated == []
    assert skipped == ["lxd", "snapd"]
    pkgs = [p for _, p, _ in sync.split_stanzas(new)]
    assert pkgs == [("lxd",), ("snapd",), ("new",)]


def test_blocklisted_stanza_kept_before_added_neighbour():
    """An added stanza upstream-placed after the twin must not jump it."""
    added_stanza = '[[FileDigestGroup]]\npackage = "new"\npath = "/z"\n'
    local = SYSCTL_HEADER + TXNUPD + SURVIVOR
    upstream = SYSCTL_HEADER + TXNUPD + added_stanza + SURVIVOR
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert changed
    assert added == 1
    assert removed == []
    assert updated == []
    assert skipped == ["txnupd-maintenance-tools"]
    assert (new.index('"txnupd-maintenance-tools"') < new.index('"new"')
            < new.index('"kept"'))


def test_blocklisted_stanza_kept_after_added_neighbour():
    """An added stanza upstream-placed before the twin must not jump it."""
    added_stanza = '[[FileDigestGroup]]\npackage = "new"\npath = "/z"\n'
    local = SYSCTL_HEADER + SURVIVOR + TXNUPD
    upstream = SYSCTL_HEADER + SURVIVOR + added_stanza + TXNUPD
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert changed
    assert added == 1
    assert removed == []
    assert updated == []
    assert skipped == ["txnupd-maintenance-tools"]
    assert (new.index('"kept"') < new.index('"new"')
            < new.index('"txnupd-maintenance-tools"'))


def test_blocklisted_stanza_kept_between_added_neighbours():
    """Added stanzas on both sides stay on their own side of the twin."""
    new1 = '[[FileDigestGroup]]\npackage = "new1"\npath = "/n1"\n'
    new2 = '[[FileDigestGroup]]\npackage = "new2"\npath = "/n2"\n'
    kept2 = '[[FileDigestGroup]]\npackage = "kept2"\npath = "/y2"\n'
    local = SYSCTL_HEADER + SURVIVOR + TXNUPD + kept2
    upstream = SYSCTL_HEADER + SURVIVOR + new1 + TXNUPD + new2 + kept2
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert changed
    assert added == 2
    assert removed == []
    assert updated == []
    assert skipped == ["txnupd-maintenance-tools"]
    assert (new.index('"kept"') < new.index('"new1"')
            < new.index('"txnupd-maintenance-tools"')
            < new.index('"new2"') < new.index('"kept2"'))


def test_blocklisted_stanza_between_duplicate_identity_twins():
    """Same-identity neighbours stay in upstream order around the twin."""
    a_old = '[[G]]\npackage = "foo"\npath = "/x"\nhash = "AAAA"\n'
    a_new = '[[G]]\npackage = "foo"\npath = "/x"\nhash = "BBBB"\n'
    b_old = '[[G]]\npackage = "foo"\npath = "/y"\nhash = "CCCC"\n'
    b_new = '[[G]]\npackage = "foo"\npath = "/y"\nhash = "DDDD"\n'
    local = SYSCTL_HEADER + a_old + TXNUPD + b_old
    upstream = SYSCTL_HEADER + a_new + TXNUPD + b_new
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert changed
    assert removed == []
    assert skipped == ["txnupd-maintenance-tools"]
    pkgs = [p for _, p, _ in sync.split_stanzas(new)]
    assert pkgs == [("foo",), ("txnupd-maintenance-tools",), ("foo",)]


def test_blocklisted_stanza_kept_before_updated_packageless_neighbour():
    """An updated packageless neighbour keeps its upstream position."""
    p_old = '[[G]]\npath = "/x"\n'
    p_new = '[[G]]\npath = "/y"\n'
    local = SYSCTL_HEADER + TXNUPD + p_old
    upstream = SYSCTL_HEADER + TXNUPD + p_new
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert changed
    assert removed == []
    assert skipped == ["txnupd-maintenance-tools"]
    pkgs = [p for _, p, _ in sync.split_stanzas(new)]
    assert pkgs == [("txnupd-maintenance-tools",), None]


def test_blocklisted_stanza_first_when_only_stanza_locally():
    """A lone local stanza stays first when upstream adds after it."""
    new1 = '[[FileDigestGroup]]\npackage = "new1"\npath = "/n1"\n'
    new2 = '[[FileDigestGroup]]\npackage = "new2"\npath = "/n2"\n'
    local = SYSCTL_HEADER + TXNUPD
    upstream = SYSCTL_HEADER + TXNUPD + new1 + new2
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert changed
    assert added == 2
    assert removed == []
    assert skipped == ["txnupd-maintenance-tools"]
    pkgs = [p for _, p, _ in sync.split_stanzas(new)]
    assert pkgs == [("txnupd-maintenance-tools",), ("new1",), ("new2",)]


def test_duplicate_blocklisted_stanzas_both_kept():
    """Two local records sharing a twin are both kept, in local order."""
    twin2 = TXNUPD.replace(
        '"/usr/share/dbus-1/system.d/org.opensuse.tukit.Updated.conf"',
        '"/usr/share/dbus-1/system.d/org.opensuse.tukit.Other.conf"')
    local = SYSCTL_HEADER + TXNUPD + SURVIVOR + twin2
    upstream = SYSCTL_HEADER + TXNUPD + SURVIVOR
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, {"txnupd-maintenance-tools"})
    assert not changed
    assert new is None
    assert removed == []
    assert skipped == ["txnupd-maintenance-tools"]
    # On rewrite both records are still kept, grouped at the twin.
    new_stanza = '[[FileDigestGroup]]\npackage = "new"\npath = "/z"\n'
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, SYSCTL_HEADER + TXNUPD + SURVIVOR + new_stanza,
        {"txnupd-maintenance-tools"})
    assert changed
    assert added == 1
    assert removed == []
    assert skipped == ["txnupd-maintenance-tools"]
    pkgs = [p for _, p, _ in sync.split_stanzas(new)]
    assert pkgs == [("txnupd-maintenance-tools",),
                    ("txnupd-maintenance-tools",), ("kept",), ("new",)]


def test_changed_stanza_counts_as_updated_not_added():
    """Same (table, packages) identity, new content: the summary must
    report one update and zero additions, not both."""
    local = SYSCTL_HEADER + SURVIVOR
    changed_stanza = SURVIVOR.replace('"/y"', '"/z"')
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, SYSCTL_HEADER + changed_stanza, set())
    assert changed
    assert added == 0
    assert updated == ["[[FileDigestGroup]] for kept (content updated)"]
    assert removed == []
    assert '"/z"' in new


def test_package_re_trailing_comment():
    """`package = "x" # comment` must still match (generator parity)."""
    stanza = '[[G]]\npackage = "snapd" # trailing comment\npath = "/x"\n'
    assert sync._stanza_packages(stanza) == ("snapd",)


def test_packages_re_multiline():
    """Multiline `packages = [...]` arrays must parse (DOTALL parity)."""
    stanza = '[[G]]\npackages = [\n  "aaa",\n  "bbb",\n]\npath = "/x"\n'
    assert sync._stanza_packages(stanza) == ("aaa", "bbb")


def test_comment_attaches_to_following_stanza():
    """Deleting stanza N-1 must not eat stanza N's leading comment."""
    local = (
        SYSCTL_HEADER
        + '[[G]]\npackage = "aaa"\npath = "/x"\n'
        + '\n# keep me with bbb\n'
        + '[[G]]\npackage = "bbb"\npath = "/y"\n'
    )
    upstream = SYSCTL_HEADER + '[[G]]\npackage = "bbb"\npath = "/y"\n'
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, set())
    assert changed
    assert "# keep me with bbb" in new
    assert '"bbb"' in new
    assert '"aaa"' not in new
    assert removed == ["[[G]] for aaa"]
    assert updated == []


def test_upstream_deletions_reported():
    """Removed stanzas are returned for the log/PR body, never silent."""
    local = SYSCTL_HEADER + LXD
    survivor = '[[FileDigestGroup]]\npackage = "kept"\npath = "/y"\n'
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, SYSCTL_HEADER + survivor, set())
    assert changed
    assert removed == ["[[FileDigestGroup]] for lxd"]
    assert updated == []
    assert '"kept"' in new
    assert updated == []


def test_in_place_update_is_not_a_deletion():
    """A hash bump on the same (table, package) reads as updated, not removed."""
    old = ("[[FileDigestGroup]]\npackage = \"foo\"\n"
           "hash = \"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA\"\n")
    new_stanza = ("[[FileDigestGroup]]\npackage = \"foo\"\n"
                  "hash = \"BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB\"\n")
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        SYSCTL_HEADER + old, SYSCTL_HEADER + new_stanza, set())
    assert changed
    # A changed stanza is an update, not an addition: counting it in
    # `added` too double-counted the change in the sync summary.
    assert added == 0
    assert removed == []
    assert updated == ["[[FileDigestGroup]] for foo (content updated)"]
    assert "BBBB" in new


def test_packageless_stanza_added_is_counted():
    """A new stanza without package info still counts as added."""
    stanza = "[[FileDigestGroup]]\npath = \"/x\"\n"
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        SYSCTL_HEADER, SYSCTL_HEADER + stanza, set())
    assert changed
    assert added == 1
    assert 'path = "/x"' in new
    # ... and an identical one is not re-added.
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        SYSCTL_HEADER + stanza, SYSCTL_HEADER + stanza, set())
    assert not changed
    assert added == 0


def test_empty_packages_list_is_not_blocklisted():
    """`packages = []` matches the generator: kept, never silently dropped."""
    stanza = "[[G]]\npackages = []\npath = \"/x\"\n"
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        SYSCTL_HEADER, SYSCTL_HEADER + stanza, set())
    assert changed
    assert added == 1
    assert removed == [] and skipped == []


def test_header_only_upstream_raises():
    """Header/comment-only upstream must fail closed, not wipe the file."""
    try:
        sync.plan_merge(SYSCTL_HEADER + LXD, SYSCTL_HEADER, set())
    except RuntimeError as e:
        assert "no stanzas" in str(e), e
    else:
        raise AssertionError("header-only upstream did not raise")


def test_rewrite_keeps_single_blank_line():
    """Rewritten files separate stanzas with exactly one blank line."""
    local = (SYSCTL_HEADER
             + '[[G]]\npackage = "aaa"\npath = "/x"\n'
             + '\n# keep me with bbb\n'
             + '[[G]]\npackage = "bbb"\npath = "/y"\n')
    upstream = (SYSCTL_HEADER
                + '[[G]]\npackage = "bbb"\npath = "/y"\n'
                + '[[G]]\npackage = "ccc"\npath = "/z"\n')
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        local, upstream, set())
    assert changed
    assert "\n\n\n" not in new, repr(new)
    assert "# keep me with bbb\n[[G]]\npackage = \"bbb\"" in new


def test_branch_override_validation():
    """Unknown --branch flavors fail with usage error, not silent defaults."""
    import io
    from contextlib import redirect_stderr
    old_argv = sys.argv
    try:
        for bad in ("opensuse=a,foo=b", "opensuse=a,bar"):
            sys.argv = ["sync", "--branch", bad, "--dry-run"]
            try:
                with redirect_stderr(io.StringIO()):
                    sync.main()
            except SystemExit as e:
                assert e.code == 2, (bad, e.code)
            else:
                raise AssertionError(f"--branch {bad!r} did not fail")
    finally:
        sys.argv = old_argv


def test_empty_upstream_raises():
    """An empty upstream response must fail closed, not delete everything."""
    try:
        sync.plan_merge(SYSCTL_HEADER + LXD, "\n", set())
    except RuntimeError as e:
        assert "empty upstream" in str(e), e
    else:
        raise AssertionError("empty upstream did not raise")


def test_provenance_pin_update_replaces_and_appends():
    """Sync-owned pin lines are replaced in place, missing ones appended."""
    import pathlib
    import tempfile
    d = tempfile.mkdtemp()
    prov = os.path.join(d, "PROVENANCE")
    with open(prov, "w") as f:
        f.write("# opensuse: opensuse @ AAA (2026-01-01)\n"
                "# opensuse-whitelists: opensuse @ OLD (2025-01-01)\n")
    old, sync.PROVENANCE_FILE = sync.PROVENANCE_FILE, pathlib.Path(prov)
    try:
        sync.update_provenance_pins(
            {"opensuse": ("opensuse", "NEW" + "0" * 37, "2026-10-11")})
        text = open(prov).read()
    finally:
        sync.PROVENANCE_FILE = old
    assert "OLD" not in text
    assert text.count("-whitelists:") == 1
    assert "# opensuse-whitelists: opensuse @ " in text


def test_generator_rewrite_pins_roundtrip():
    """--refresh persists pins into the script or the PR rots on --check."""
    import re
    import tempfile
    with open(os.path.join(HERE, "generate-distro-configs.py")) as f:
        src = f.read()
    m = re.search(r'"opensuse": \(\s*"([0-9a-f]{40})",\s*"(\d{4}-\d{2}-\d{2})",',
                  src)
    sha = m.group(1)
    d = tempfile.mkdtemp()
    path = sync.Path(os.path.join(d, "gen.py"))
    path.write_text(src)
    gen.rewrite_pins(path, {"opensuse": ("f" * 40, "2026-12-31")})
    out = path.read_text()
    assert "f" * 40 in out and "2026-12-31" in out
    assert sha not in out
    # Idempotent: rewriting the same pins again is a no-op diff.
    gen.rewrite_pins(path, {"opensuse": ("f" * 40, "2026-12-31")})
    assert path.read_text() == out


def test_provenance_strip_keeps_rest():
    text = ("# opensuse: opensuse @ AAA (2026-01-01)\n"
            "# opensuse-whitelists: opensuse @ BBB (2026-10-09)\n"
            "# Extra Filters appended\n")
    stripped = gen.strip_sync_owned_provenance(text)
    assert "-whitelists:" not in stripped
    assert "# opensuse: opensuse @ AAA (2026-01-01)" in stripped
    assert "# Extra Filters appended" in stripped


def test_check_rs_files_returns_regen_set():
    """--check compares the manifest against the regenerated file set."""
    got = gen.check_rs_files(["a.toml", "b.toml"])
    assert got == ["a.toml", "b.toml"]


CUPS_STALE = (
    '[[FileDigestGroup]]\n'
    'package = "cups"\n'
    'type = "dbus"\n'
    '[[FileDigestGroup.digests]]\n'
    'path = "/usr/share/dbus-1/system.d/cups.conf"\n'
    'hash = "013f81b330170be3629bae66b26828beb6a6e7885c0f00e50c971acc1816a0d7"\n'
    'digester = "xml"\n'
)
CUPS_ADJUDICATED = (
    '[[FileDigestGroup]]\n'
    'package = "cups"\n'
    'type = "dbus"\n'
    '[[FileDigestGroup.digests]]\n'
    'path = "/usr/share/dbus-1/system.d/cups.conf"\n'
    'hash = "1bbed8c1ecac00e546a3659235855aa2e88ec1142b3908b3d662e68ad4e664fe"\n'
    'digester = "xml"\n'
)
DBUS_HEADER = "# dbus whitelist\n\n"


def test_digest_adjudication_repairs_stale_local():
    """A stale local record is rewritten to the adjudicated hash (#760)."""
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        DBUS_HEADER + CUPS_STALE, DBUS_HEADER + CUPS_STALE, set(),
        filename="dbus-services.toml", gen_mod=gen)
    assert changed
    assert "1bbed8c1ecac00e5" in new
    assert "013f81b330170be3" not in new
    assert added == 0 and updated == [] and removed == []


def test_digest_adjudication_no_phantom_update():
    """Adjudicated local vs stale upstream: no update, no change."""
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        DBUS_HEADER + CUPS_ADJUDICATED, DBUS_HEADER + CUPS_STALE, set(),
        filename="dbus-services.toml", gen_mod=gen)
    assert not changed, (added, updated, removed)
    assert new is None


def _qsnapper_stanza(bug, conf_hash):
    return (
        '[[FileDigestGroup]]\n'
        'package  = "qsnapper"\n'
        f'bug      = "{bug}"\n'
        'type     = "dbus"\n'
        '[[FileDigestGroup.digests]]\n'
        'path     = "/usr/share/dbus-1/system.d/'
        'com.presire.qsnapper.Operations.conf"\n'
        'digester = "xml"\n'
        f'hash     = "{conf_hash}"\n'
    )


QSNAPPER_DUPLICATE = (
    _qsnapper_stanza(
        "bsc#1261537",
        "4ebd3fcf900e113e6d7a9a1e95ff7b32c4ab177723b8660030917313113a58ea",
    )
    + "\n# TODO: merge with entry above once qsnapper 1.4.x is "
      "in Factory\n"
    + _qsnapper_stanza(
        "bsc#1288229",
        "9f285cc77c7b39ab5b826268a8d60a54286458f31e06dbaac52863027ab0ee00",
    )
)
QSNAPPER_MERGED = (
    '[[FileDigestGroup]]\n'
    'package  = "qsnapper"\n'
    'bugs     = ["bsc#1261537", "bsc#1288229"]\n'
    'type     = "dbus"\n'
    '[[FileDigestGroup.digests]]\n'
    'path     = "/usr/share/dbus-1/system.d/'
    'com.presire.qsnapper.Operations.conf"\n'
    'digester = "xml"\n'
    'hash     = "9f285cc77c7b39ab5b826268a8d60a54286458f31e06dbaac528630'
    '27ab0ee00"\n'
)


def test_digest_stanza_merge_no_phantom_readd():
    """Merged local vs duplicate upstream: no re-add, no change (#1803)."""
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        DBUS_HEADER + QSNAPPER_MERGED, DBUS_HEADER + QSNAPPER_DUPLICATE,
        set(), filename="dbus-services.toml", gen_mod=gen)
    assert not changed, (added, updated, removed)
    assert new is None


def test_digest_stanza_merge_repairs_duplicate_local():
    """A duplicate local pair is merged by the sync (#1803)."""
    changed, new, added, updated, removed, skipped = sync.plan_merge(
        DBUS_HEADER + QSNAPPER_DUPLICATE, DBUS_HEADER + QSNAPPER_DUPLICATE,
        set(), filename="dbus-services.toml", gen_mod=gen)
    assert changed
    assert new.count('package  = "qsnapper"') == 1, new
    assert 'bugs     = ["bsc#1261537", "bsc#1288229"]' in new, new
    assert "TODO" not in new, new
    assert added == 0 and updated == [] and removed == []


def _rpm_grant(findings):
    paths = ('["/usr/lib64/librpm.so.10.2.1", '
             '"/usr/lib64/librpmio.so.10.2.1", '
             '"/usr/lib64/librpmsign.so.10.2.1"]')
    return ("[[FileGrants]]\npackage = \"rpm\"\n"
            "paths = %s\nfindings = [%s]\n"
            "reason = \"upstream grant\"\n"
            % (paths, ", ".join('"%s"' % f for f in findings)))


def test_sync_rejects_adopted_suppression_in_whitelist():
    """A [[FileGrants]] stanza upstream carries in a sync-managed
    whitelist file duplicates the generator's appended grant; the
    daily sync fails naming it instead of merging it in, and grant
    coverage split between opensuse.toml and a whitelist file
    counts (issue #1752)."""
    import tempfile
    from pathlib import Path
    with tempfile.TemporaryDirectory() as tmp:
        flavor_dir = Path(tmp)
        cases = [
            {"cron-whitelist.toml": _rpm_grant(
                ["postin-without-ldconfig",
                 "library-without-ldconfig-postun"])},
            {"opensuse.toml": _rpm_grant(["postin-without-ldconfig"]),
             "cron-whitelist.toml": _rpm_grant(
                 ["library-without-ldconfig-postun"])},
            {"security.toml": 'AtomicAllowedDirs = ["/srv/"]\n'},
        ]
        for upstream_texts in cases:
            try:
                sync.assert_no_adopted_suppressions(
                    gen, flavor_dir, upstream_texts)
            except AssertionError:
                continue
            raise AssertionError(
                "adopted suppression accepted: %r" % upstream_texts)
        # Unrelated upstream content syncs as before.
        sync.assert_no_adopted_suppressions(
            gen, flavor_dir,
            {"cron-whitelist.toml": SURVIVOR,
             "opensuse.toml": "Filters = []\n"})


def test_sync_rejects_suppression_in_preserved_local_header():
    """plan_merge preserves the local file header verbatim, so a
    top-level suppression key there ships through the upstream-tip
    guard alone: the post-merge union (upstream non-sync files,
    merged sync-managed results, python-stems.toml) is guarded
    before any file is written, whether the merge changed the file
    or left it untouched (issue #1752)."""
    import tempfile
    from pathlib import Path
    pattern = gen.EXTRA_FILTERS[0][0]
    headers = [
        'AtomicAllowedDirs = ["/srv/"]\n',
        "Filters = ['%s']\n" % pattern,
        'SystemdPresetPackages = ["systemd"]\n',
    ]
    upstream = {"cron-whitelist.toml": SURVIVOR,
                "opensuse.toml": "Filters = []\n"}
    with tempfile.TemporaryDirectory() as tmp:
        flavor_dir = Path(tmp)
        for header in headers:
            local = header + "\n" + SURVIVOR
            # Unchanged merge: the shipped file is the local copy.
            changed, new, *_ = sync.plan_merge(local, SURVIVOR, set())
            assert not changed
            # Changed merge: the header is rewritten back verbatim.
            changed, new, *_ = sync.plan_merge(
                local, SURVIVOR + LXD, set())
            assert changed and header.strip() in new
            for merged in (local, new):
                try:
                    sync.assert_no_adopted_suppressions(
                        gen, flavor_dir, upstream,
                        {"cron-whitelist.toml": merged})
                except AssertionError as e:
                    assert "cron-whitelist.toml" in str(e), e
                else:
                    raise AssertionError(
                        "preserved local header accepted: %r" % header)
        # A clean merged result syncs as before.
        sync.assert_no_adopted_suppressions(
            gen, flavor_dir, upstream,
            {"cron-whitelist.toml": SURVIVOR})


def main():
    tests = [v for k, v in sorted(globals().items())
             if k.startswith("test_") and callable(v)]
    failed = 0
    for t in tests:
        try:
            t()
        except AssertionError as e:
            failed += 1
            print(f"FAIL {t.__name__}: {e}")
        except Exception as e:  # noqa: BLE001 - an unexpected exception is a failure too
            failed += 1
            print(f"FAIL {t.__name__}: unexpected {type(e).__name__}: {e}")
        else:
            print(f"ok {t.__name__}")
    print(f"{len(tests) - failed}/{len(tests)} passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
