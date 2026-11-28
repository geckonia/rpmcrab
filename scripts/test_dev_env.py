#!/usr/bin/env python3
"""Fail-closed tests for scripts/dev-env.sh.

The script prints the BINDGEN_EXTRA_CLANG_ARGS / LIBRARY_PATH exports a
librpm build needs, derived from pkg-config, and is a no-op when
pkg-config or rpm.pc is missing. The tests drive it through a stub
pkg-config so they are deterministic on hosts without rpm.

Run:  python3 scripts/test_dev_env.py
"""

import os
import shutil
import stat
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
SCRIPT = os.path.join(HERE, "dev-env.sh")
BASH = shutil.which("bash")

CFLAGS = "-I/opt/fake/rpm/include -D_FILE_OFFSET_BITS=64 -I/opt/fake/popt/include"
LIBDIR = "/opt/fake/rpm/lib"

STUB = """#!/bin/sh
# Stub pkg-config: answers for rpm only.
if [ "$1" = "--exists" ] && [ "$2" = "rpm" ]; then
  exit 0
fi
if [ "$1" = "--cflags" ] && [ "$2" = "rpm" ]; then
  echo "{cflags}"
  exit 0
fi
if [ "$1" = "--variable=libdir" ] && [ "$2" = "rpm" ]; then
  echo "{libdir}"
  exit 0
fi
exit 1
""".format(cflags=CFLAGS, libdir=LIBDIR)

STUB_NO_RPM = """#!/bin/sh
# Stub pkg-config: rpm.pc is not installed.
exit 1
"""

STUB_CFLAG_FAIL = """#!/bin/sh
# Stub pkg-config: rpm.pc exists, but --cflags fails (malformed .pc).
if [ "$1" = "--exists" ] && [ "$2" = "rpm" ]; then
  exit 0
fi
exit 1
"""

STUB_LIBDIR_FAIL = """#!/bin/sh
# Stub pkg-config: rpm.pc exists and --cflags works, --variable=libdir fails.
if [ "$1" = "--exists" ] && [ "$2" = "rpm" ]; then
  exit 0
fi
if [ "$1" = "--cflags" ] && [ "$2" = "rpm" ]; then
  echo "{cflags}"
  exit 0
fi
exit 1
""".format(cflags=CFLAGS)

META_LIBDIR = "/opt/fake$dir/rpm/lib"

META_CFLAGS = '-I/opt/fake"q/include -D_X=`tick`'
META_ALL_LIBDIR = "/opt/fake\\dir/lib"

STUB_META_ALL = """#!/bin/sh
# Stub pkg-config: values carry quote, backtick and backslash characters
# that must round-trip through eval literally.
if [ "$1" = "--exists" ] && [ "$2" = "rpm" ]; then
  exit 0
fi
if [ "$1" = "--cflags" ] && [ "$2" = "rpm" ]; then
  echo '{cflags}'
  exit 0
fi
if [ "$1" = "--variable=libdir" ] && [ "$2" = "rpm" ]; then
  echo '{libdir}'
  exit 0
fi
exit 1
""".format(cflags=META_CFLAGS, libdir=META_ALL_LIBDIR)

STUB_META = """#!/bin/sh
# Stub pkg-config: the libdir carries a $ that must reach the variable
# literally, not as an expansion at eval time.
if [ "$1" = "--exists" ] && [ "$2" = "rpm" ]; then
  exit 0
fi
if [ "$1" = "--cflags" ] && [ "$2" = "rpm" ]; then
  echo "{cflags}"
  exit 0
fi
if [ "$1" = "--variable=libdir" ] && [ "$2" = "rpm" ]; then
  echo '{libdir}'
  exit 0
fi
exit 1
""".format(cflags=CFLAGS, libdir=META_LIBDIR)


def _write_stub(tmp, content):
    path = os.path.join(tmp, "pkg-config")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(content)
    os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return path


def _run(env, args=None):
    # Absolute bash: the no-op test runs with a PATH that has no bash.
    return subprocess.run(
        [BASH, SCRIPT] + (args or []),
        cwd=REPO, capture_output=True, text=True, env=env,
    )


def _env_with_stub(tmp):
    env = dict(os.environ)
    env["PATH"] = tmp + os.pathsep + env.get("PATH", "")
    # Scrub the variables under test: a caller that already eval'd the
    # script (e.g. the local gate) would otherwise leak into the eval
    # round-trip assertions below.
    env.pop("BINDGEN_EXTRA_CLANG_ARGS", None)
    env.pop("LIBRARY_PATH", None)
    return env


def test_prints_exports_from_pkg_config():
    """Both export lines carry the pkg-config values."""
    with tempfile.TemporaryDirectory() as tmp:
        _write_stub(tmp, STUB)
        proc = _run(_env_with_stub(tmp))
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == (
        f'export BINDGEN_EXTRA_CLANG_ARGS="{CFLAGS}"\n'
        f'export LIBRARY_PATH="{LIBDIR}${{LIBRARY_PATH:+:$LIBRARY_PATH}}"\n'
    ), proc.stdout


def test_eval_sets_variables():
    """eval of the output sets both variables in the calling shell."""
    with tempfile.TemporaryDirectory() as tmp:
        _write_stub(tmp, STUB)
        env = _env_with_stub(tmp)
        proc = subprocess.run(
            [BASH, "-c",
             'eval "$(bash scripts/dev-env.sh)"; '
             'printf "%s|%s" "$BINDGEN_EXTRA_CLANG_ARGS" "$LIBRARY_PATH"'],
            cwd=REPO, capture_output=True, text=True, env=env,
        )
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == f"{CFLAGS}|{LIBDIR}", proc.stdout


def test_eval_preserves_existing_library_path():
    """A pre-set LIBRARY_PATH is kept after the derived libdir."""
    with tempfile.TemporaryDirectory() as tmp:
        _write_stub(tmp, STUB)
        env = _env_with_stub(tmp)
        env["LIBRARY_PATH"] = "/existing/lib"
        proc = subprocess.run(
            [BASH, "-c",
             'eval "$(bash scripts/dev-env.sh)"; printf "%s" "$LIBRARY_PATH"'],
            cwd=REPO, capture_output=True, text=True, env=env,
        )
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == f"{LIBDIR}:/existing/lib", proc.stdout


def test_noop_without_pkg_config():
    """No output and exit 0 when pkg-config is not on PATH."""
    with tempfile.TemporaryDirectory() as tmp:
        env = {"PATH": tmp}
        proc = _run(env)
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == "", proc.stdout


def test_noop_without_rpm_pc():
    """No output and exit 0 when pkg-config cannot find rpm.pc."""
    with tempfile.TemporaryDirectory() as tmp:
        _write_stub(tmp, STUB_NO_RPM)
        proc = _run(_env_with_stub(tmp))
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == "", proc.stdout


def test_failing_value_query_fails_with_no_output():
    """A value query failing after --exists succeeds is a failure, not an
    empty export: the script must exit non-zero with empty stdout."""
    for stub in (STUB_CFLAG_FAIL, STUB_LIBDIR_FAIL):
        with tempfile.TemporaryDirectory() as tmp:
            _write_stub(tmp, stub)
            proc = _run(_env_with_stub(tmp))
        assert proc.returncode != 0, proc.stdout + proc.stderr
        assert proc.stdout == "", proc.stdout


def test_eval_takes_dollar_literally():
    """A $ in a pkg-config value reaches the variable literally."""
    with tempfile.TemporaryDirectory() as tmp:
        _write_stub(tmp, STUB_META)
        env = _env_with_stub(tmp)
        proc = subprocess.run(
            [BASH, "-c",
             'eval "$(bash scripts/dev-env.sh)"; printf "%s" "$LIBRARY_PATH"'],
            cwd=REPO, capture_output=True, text=True, env=env,
        )
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == META_LIBDIR, proc.stdout


def test_eval_round_trips_quote_backtick_backslash():
    """Values carrying " ` and \\ survive eval byte-identical."""
    with tempfile.TemporaryDirectory() as tmp:
        _write_stub(tmp, STUB_META_ALL)
        env = _env_with_stub(tmp)
        proc = subprocess.run(
            [BASH, "-c",
             'eval "$(bash scripts/dev-env.sh)"; '
             'printf "%s|%s" "$BINDGEN_EXTRA_CLANG_ARGS" "$LIBRARY_PATH"'],
            cwd=REPO, capture_output=True, text=True, env=env,
        )
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout == f"{META_CFLAGS}|{META_ALL_LIBDIR}", proc.stdout


def test_unknown_argument_fails():
    """An unexpected argument fails instead of being silently ignored."""
    proc = _run(dict(os.environ), args=["--bogus"])
    assert proc.returncode != 0
    assert proc.stdout == "", proc.stdout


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
