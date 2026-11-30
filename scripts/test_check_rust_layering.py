#!/usr/bin/env python3
"""Fail-closed tests for scripts/check-rust-layering.sh.

The gate runs against synthetic manifests and sources in temp dirs:
the TOML checks (forbidden keys, tables, and packages), the
`process::exit(` check (qualified and bare spellings, imports,
strings and comments), and the fail-closed behaviour on empty
scans, unreadable files, and missing tools.

Run:  python3 scripts/test_check_rust_layering.py
"""

import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
SCRIPT = os.path.join(HERE, "check-rust-layering.sh")

NAMES = ["clap", "clap_complete", "clap_mangen", "tracing-subscriber", "rpmcrab"]
HEADER_FORMS = [
    "[dependencies.{name}]",
    "[dev-dependencies.{name}]",
    "[target.'cfg(unix)'.dependencies.{name}]",
]


def _run_full(manifest):
    """Run the gate against a synthetic manifest; return the process."""
    return _run_full_src(manifest, {"lib.rs": "// clean core\n"})


def _run_full_src(manifest, sources):
    """Run the gate against a synthetic manifest and core sources
    (`sources` maps a path under `src/` to its content); return the
    process."""
    with tempfile.TemporaryDirectory() as tmp:
        core = os.path.join(tmp, "crates", "rpmcrab-core")
        srcdir = os.path.join(core, "src")
        os.makedirs(srcdir)
        with open(os.path.join(core, "Cargo.toml"), "w", encoding="utf-8") as fh:
            fh.write(manifest)
        for rel, content in sources.items():
            path = os.path.join(srcdir, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(content)
        return subprocess.run(
            ["bash", SCRIPT], cwd=tmp, capture_output=True, text=True
        )


CLEAN_MANIFEST = "[package]\nname = \"rpmcrab-core\"\n\n[dependencies]\nserde = \"1\"\n"


def _run(manifest):
    """Run the gate against a synthetic manifest; return its exit code."""
    return _run_full(manifest).returncode


def test_table_headers_fail():
    """Every forbidden name as a table header, in every spelling, fails."""
    for name in NAMES:
        for form in HEADER_FORMS:
            manifest = "[package]\nname = \"rpmcrab-core\"\n\n" + form.format(name=name) + "\n"
            rc = _run(manifest)
            assert rc == 1, (name, form, rc)


def test_table_headers_with_whitespace_around_dot_fail():
    """TOML dotted keys allow whitespace around the dot, so
    `[dependencies . <name>]` (and the one-sided variants) must fail
    like the tight spelling."""
    forms = [
        "[dependencies . {name}]",
        "[dependencies. {name}]",
        "[dependencies .{name}]",
        "[dev-dependencies . {name}]",
        "[target.'cfg(unix)'.dependencies . {name}]",
    ]
    for name in NAMES:
        for form in forms:
            manifest = "[package]\nname = \"rpmcrab-core\"\n\n" + form.format(name=name) + "\n"
            rc = _run(manifest)
            assert rc == 1, (name, form, rc)


def test_renamed_dependencies_fail():
    """A Cargo rename (`alias = { package = "<name>", ... }`, a
    `[dependencies.alias]` table with a `package = "<name>"` line, or a
    multi-line inline table) must fail like the plain spelling: the
    dependency is the forbidden crate under another key."""
    for name in NAMES:
        forms = [
            f'alias = {{ package = "{name}", version = "1" }}\n',
            f'alias = {{ version = "1", package = "{name}" }}\n',
            f"[dependencies.alias]\npackage = \"{name}\"\nversion = \"1\"\n",
            f"alias = {{\n  package = \"{name}\",\n  version = \"1\",\n}}\n",
            f"alias = {{ package = '{name}', version = '1' }}\n",
        ]
        for form in forms:
            manifest = "[package]\nname = \"rpmcrab-core\"\n\n" + form
            proc = _run_full(manifest)
            assert proc.returncode == 1, (name, form, proc.stdout, proc.stderr)


def test_renamed_clean_and_comment_mentions_pass():
    """A rename of an unrelated crate passes, and a `package =` line in
    a comment is not a dependency."""
    manifest = (
        "[package]\nname = \"rpmcrab-core\"\n\n"
        'alias = { package = "serde", version = "1" }\n'
    )
    assert _run(manifest) == 0, manifest
    manifest = (
        "[package]\nname = \"rpmcrab-core\"\n\n"
        '# myclap = { package = "clap" }\n'
        "[dependencies]\nserde = \"1\"\n"
    )
    assert _run(manifest) == 0, manifest


def test_bare_mention_passes():
    """A bare mention of a forbidden name outside a header passes."""
    manifest = (
        "[package]\nname = \"rpmcrab-core\"\n\n"
        "# clap_complete is a CLI concern, kept out of the core crate\n"
        "[dependencies]\nserde = \"1\"\n"
    )
    assert _run(manifest) == 0, manifest


def test_clean_manifest_passes():
    """An unrelated dependency table passes."""
    manifest = (
        "[package]\nname = \"rpmcrab-core\"\n\n"
        "[dependencies]\nserde = \"1\"\n"
    )
    assert _run(manifest) == 0, manifest


def _run_in(tmp):
    """Run the gate with `tmp` as the working directory."""
    proc = subprocess.run(
        ["bash", SCRIPT], cwd=tmp, capture_output=True, text=True
    )
    return proc.returncode


def test_missing_manifest_fails():
    """No manifest at all is a failure, not a vacuous pass."""
    with tempfile.TemporaryDirectory() as tmp:
        assert _run_in(tmp) == 1


def test_unreadable_manifest_fails():
    """An unreadable manifest is a failure, not a vacuous pass."""
    if os.geteuid() == 0:
        return  # root reads through mode 000, so the gate cannot fail
    with tempfile.TemporaryDirectory() as tmp:
        core = os.path.join(tmp, "crates", "rpmcrab-core")
        os.makedirs(core)
        manifest = os.path.join(core, "Cargo.toml")
        with open(manifest, "w", encoding="utf-8") as fh:
            fh.write("[package]\nname = \"rpmcrab-core\"\n")
        os.chmod(manifest, 0)
        try:
            assert _run_in(tmp) == 1
        finally:
            os.chmod(manifest, 0o644)


def test_grep_error_fails():
    """A manifest grep cannot read (here: a directory in place of
    the manifest file, so grep exits 2) fails instead of passing
    vacuously like a no-match."""
    with tempfile.TemporaryDirectory() as tmp:
        core = os.path.join(tmp, "crates", "rpmcrab-core")
        os.makedirs(os.path.join(core, "Cargo.toml"))
        assert _run_in(tmp) == 1


def test_process_exit_in_core_src_fails():
    """A `process::exit` call under the core tree is a layering
    violation (#1624)."""
    proc = _run_full_src(
        CLEAN_MANIFEST, {"lib.rs": "fn f() {\n    std::process::exit(1);\n}\n"}
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr


def test_process_exit_comment_mention_passes():
    """Naming the call in a comment (the `lint.rs` module doc states
    the rule that way) does not trip the gate."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "// This crate never calls `std::process::exit`.\n"},
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "//! Never calls `std::process::exit()`.\n"},
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_process_exit_in_nested_module_fails():
    """The check covers nested modules, not just the crate root."""
    proc = _run_full_src(
        CLEAN_MANIFEST, {"checks/mod.rs": "std::process::exit(4);\n"}
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr


def test_real_manifest_passes():
    """The gate still passes on the real core manifest."""
    proc = subprocess.run(
        ["bash", SCRIPT], cwd=REPO, capture_output=True, text=True
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_forbidden_key_with_leading_whitespace_fails():
    """An indented forbidden key fails like a flush one: the pattern
    must tolerate leading whitespace on every grep."""
    manifest = (
        "[package]\nname = \"rpmcrab-core\"\n\n"
        "[dependencies]\n  clap = \"4\"\n"
    )
    assert _run(manifest) == 1, manifest


def test_forbidden_table_with_leading_whitespace_fails():
    """An indented forbidden table header fails like a flush one."""
    manifest = (
        "[package]\nname = \"rpmcrab-core\"\n\n"
        "  [dependencies.clap]\nversion = \"4\"\n"
    )
    assert _run(manifest) == 1, manifest


def test_violation_output_names_the_hit():
    """A TOML violation prints the offending file:line, not just the
    generic message."""
    proc = _run_full(
        "[package]\nname = \"rpmcrab-core\"\n\n[dependencies]\nclap = \"4\"\n"
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr
    assert "Cargo.toml:5:" in proc.stderr, proc.stderr


def test_no_command_fails_closed():
    """With no external commands on PATH (grep missing, so every
    lookup fails 127), the gate fails instead of passing vacuously."""
    import shutil

    bash = shutil.which("bash")
    assert bash is not None
    with tempfile.TemporaryDirectory() as tmp:
        core = os.path.join(tmp, "crates", "rpmcrab-core")
        os.makedirs(os.path.join(core, "src"))
        with open(os.path.join(core, "Cargo.toml"), "w", encoding="utf-8") as fh:
            fh.write(CLEAN_MANIFEST)
        with open(os.path.join(core, "src", "lib.rs"), "w", encoding="utf-8") as fh:
            fh.write("// clean core\n")
        proc = subprocess.run(
            [bash, SCRIPT],
            cwd=tmp,
            capture_output=True,
            text=True,
            env={"PATH": "/nonexistent"},
        )
        assert proc.returncode == 1, proc.stdout + proc.stderr


def test_process_exit_spellings_fail():
    """Qualified spellings of the call fail: with and without the
    `std::` prefix, with a leading `::`, and with whitespace around
    the `::` and before the paren."""
    spellings = [
        "std::process::exit(1);",
        "process::exit(1);",
        "::std::process::exit(1);",
        "::process::exit(1);",
        "std :: process :: exit (1);",
        "process :: exit (1);",
    ]
    for spelling in spellings:
        proc = _run_full_src(CLEAN_MANIFEST, {"lib.rs": spelling + "\n"})
        assert proc.returncode == 1, (spelling, proc.stdout + proc.stderr)


def test_process_exit_lookalike_passes():
    """An identifier ending in `process` is not the call."""
    for spelling in ["myprocess::exit(1);", "xprocess::exit(1);"]:
        proc = _run_full_src(CLEAN_MANIFEST, {"lib.rs": spelling + "\n"})
        assert proc.returncode == 0, (spelling, proc.stdout + proc.stderr)


def test_process_exit_imported_calls_fail():
    """A `use std::process::exit` import (plain, aliased, braced, or
    glob) makes a bare call the same violation."""
    cases = [
        ("use std::process::exit;\nfn f() {\n    exit(1);\n}\n", "plain import"),
        (
            "use std::process::exit as die;\nfn f() {\n    die(1);\n}\n",
            "aliased import",
        ),
        (
            "use std::process::{exit, Command};\nfn f() {\n    exit(1);\n}\n",
            "brace import",
        ),
        ("use std::process::*;\nfn f() {\n    exit(1);\n}\n", "glob import"),
        ("use std::{process::exit};\nfn f() {\n    exit(1);\n}\n", "nested import"),
    ]
    for source, label in cases:
        proc = _run_full_src(CLEAN_MANIFEST, {"lib.rs": source})
        assert proc.returncode == 1, (label, proc.stdout + proc.stderr)


def test_process_exit_import_without_call_passes():
    """Importing the name without calling it is not a violation."""
    proc = _run_full_src(
        CLEAN_MANIFEST, {"lib.rs": "use std::process::exit;\nfn f() {}\n"}
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_bare_exit_without_import_passes():
    """A bare `exit(` with no import is not the std call."""
    proc = _run_full_src(
        CLEAN_MANIFEST, {"lib.rs": "fn f() {\n    exit(1);\n}\n"}
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_process_exit_in_string_passes():
    """The call spelled inside a string literal is not a call."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "fn f() {\n    let s = \"std::process::exit(1)\";\n}\n"},
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_process_exit_in_raw_string_passes():
    """The call spelled inside a raw string literal is not a call,
    including a multi-line raw string."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "fn f() {\n    let s = r#\"std::process::exit(1)\"#;\n}\n"},
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {
            "lib.rs": "fn f() {\n    let s = r#\"line one\nstd::process::exit(1)\n\"#;\n}\n"
        },
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_process_exit_in_block_comment_passes():
    """The call inside a block comment (including a `/**` doc
    comment, a multi-line comment, and a nested comment) is not a
    call."""
    for source in [
        "/* std::process::exit(1); */\nfn f() {}\n",
        "/** doc: std::process::exit(1) is banned. */\nfn f() {}\n",
        "/*\n * std::process::exit(1);\n */\nfn f() {}\n",
        "/* outer\n /* nested std::process::exit(1); */\n still comment */\nfn f() {}\n",
    ]:
        proc = _run_full_src(CLEAN_MANIFEST, {"lib.rs": source})
        assert proc.returncode == 0, (source, proc.stdout + proc.stderr)


def test_process_exit_trailing_mention_passes():
    """A trailing mention after code does not trip the gate, and a
    lifetime before a trailing mention is not a char literal."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "fn f() {\n    let x = 1; // calls std::process::exit(1) on error\n}\n"},
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {
            "lib.rs": "fn f<'a>(x: &'a str) {\n    let _ = x; // std::process::exit(1)\n}\n"
        },
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_process_exit_on_star_line_fails():
    """Real code on a line starting with `*` is not hidden as a
    block-comment continuation."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "fn f(p: &mut i32) {\n    *p = std::process::exit(1);\n}\n"},
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr


def test_process_exit_violation_output_names_the_hit():
    """An exit violation prints the offending file:line."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "fn f() {\n    std::process::exit(1);\n}\n"},
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr
    assert "src/lib.rs:2:" in proc.stderr, proc.stderr


def test_empty_src_fails():
    """A core tree with no `.rs` files is a failure, not a vacuous
    pass."""
    proc = _run_full_src(CLEAN_MANIFEST, {})
    assert proc.returncode == 1, proc.stdout + proc.stderr


def test_src_with_only_non_rust_files_fails():
    """A core tree whose only source is not Rust fails the same way."""
    proc = _run_full_src(CLEAN_MANIFEST, {"notes.txt": "std::process::exit(1);\n"})
    assert proc.returncode == 1, proc.stdout + proc.stderr


def test_unreadable_rust_file_fails():
    """An unreadable `.rs` file is a failure, not a skipped file."""
    if os.geteuid() == 0:
        return  # root reads through mode 000, so the gate cannot fail
    with tempfile.TemporaryDirectory() as tmp:
        core = os.path.join(tmp, "crates", "rpmcrab-core")
        srcdir = os.path.join(core, "src")
        os.makedirs(srcdir)
        with open(os.path.join(core, "Cargo.toml"), "w", encoding="utf-8") as fh:
            fh.write(CLEAN_MANIFEST)
        with open(os.path.join(srcdir, "lib.rs"), "w", encoding="utf-8") as fh:
            fh.write("// clean core\n")
        unreadable = os.path.join(srcdir, "hidden.rs")
        with open(unreadable, "w", encoding="utf-8") as fh:
            fh.write("// clean too\n")
        os.chmod(unreadable, 0)
        try:
            proc = subprocess.run(
                ["bash", SCRIPT], cwd=tmp, capture_output=True, text=True
            )
            assert proc.returncode == 1, proc.stdout + proc.stderr
        finally:
            os.chmod(unreadable, 0o644)


def test_unreadable_src_subdir_fails():
    """A `.rs` file under an unreadable subdirectory is not silently
    skipped: the listing error fails the gate."""
    if os.geteuid() == 0:
        return  # root reads through mode 000, so the gate cannot fail
    with tempfile.TemporaryDirectory() as tmp:
        core = os.path.join(tmp, "crates", "rpmcrab-core")
        srcdir = os.path.join(core, "src")
        subdir = os.path.join(srcdir, "hidden")
        os.makedirs(subdir)
        with open(os.path.join(core, "Cargo.toml"), "w", encoding="utf-8") as fh:
            fh.write(CLEAN_MANIFEST)
        with open(os.path.join(srcdir, "lib.rs"), "w", encoding="utf-8") as fh:
            fh.write("// clean core\n")
        with open(os.path.join(subdir, "deep.rs"), "w", encoding="utf-8") as fh:
            fh.write("std::process::exit(1);\n")
        os.chmod(subdir, 0)
        try:
            proc = subprocess.run(
                ["bash", SCRIPT], cwd=tmp, capture_output=True, text=True
            )
            assert proc.returncode == 1, proc.stdout + proc.stderr
        finally:
            os.chmod(subdir, 0o755)


def test_process_exit_in_continued_string_passes():
    """A `\\` line continuation keeps the string going: the call
    on the continuation line is string content, not code."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "fn f() {\n    let s = \"line one\\\nstd::process::exit(1)\\\n\";\n}\n"},
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_call_after_continued_string_comment_opener_fails():
    """A `/*` on a string-continuation line is string content, not
    a comment opener: the call after the string is real code."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {
            "lib.rs": "fn f() {\n    let s = \"line one\\\n/* not a comment\";\n    std::process::exit(1);\n}\n"
        },
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr


def test_process_exit_multiline_import_calls_fail():
    """A `use` split across lines still binds the name."""
    cases = [
        (
            "use std::process::{\n    exit,\n    Command,\n};\nfn f() {\n    exit(1);\n}\n",
            "multi-line brace import",
        ),
        (
            "use std::\n    process::exit;\nfn f() {\n    exit(1);\n}\n",
            "split-path import",
        ),
        (
            "use std::process::{\n    exit as die,\n};\nfn f() {\n    die(1);\n}\n",
            "multi-line aliased import",
        ),
    ]
    for source, label in cases:
        proc = _run_full_src(CLEAN_MANIFEST, {"lib.rs": source})
        assert proc.returncode == 1, (label, proc.stdout + proc.stderr)


def test_bare_exit_definition_passes():
    """A method named `exit` alongside the import is a definition,
    not a call."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "use std::process::exit;\nimpl S {\n    fn exit(&self) {}\n}\n"},
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_bare_exit_definition_and_call_fails():
    """The definition line is ignored, but a real call on another
    line still fails."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {
            "lib.rs": "use std::process::exit;\nimpl S {\n    fn exit(&self) {}\n}\nfn f() {\n    exit(1);\n}\n"
        },
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr


def test_bare_exit_root_qualified_calls_fail():
    """A bare name with a path root (`::`, `crate::`, `self::`,
    `super::`) is still the imported name."""
    for call in ["::exit(1);", "crate::exit(1);", "self::exit(1);"]:
        proc = _run_full_src(
            CLEAN_MANIFEST,
            {"lib.rs": "use std::process::exit;\nfn f() {\n    " + call + "\n}\n"},
        )
        assert proc.returncode == 1, (call, proc.stdout + proc.stderr)
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {
            "lib.rs": "use std::process::exit;\nmod m {\n    fn f() {\n        super::exit(1);\n    }\n}\n"
        },
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr


def test_bare_exit_other_module_passes():
    """A qualified call to another module's `exit`, or a method
    call, is not the imported name."""
    for call in ["foo::exit(1);", "self.exit(1);"]:
        proc = _run_full_src(
            CLEAN_MANIFEST,
            {"lib.rs": "use std::process::exit;\nfn f() {\n    " + call + "\n}\n"},
        )
        assert proc.returncode == 0, (call, proc.stdout + proc.stderr)



def test_process_exit_other_process_module_passes():
    """A `process` module that is not `std`'s is not the call."""
    for call in [
        "foo::process::exit(1);",
        "crate::process::exit(1);",
        "a::b::process::exit(1);",
        "foo::std::process::exit(1);",
        "x.process::exit(1);",
    ]:
        proc = _run_full_src(
            CLEAN_MANIFEST, {"lib.rs": "fn f() {\n    " + call + "\n}\n"}
        )
        assert proc.returncode == 0, (call, proc.stdout + proc.stderr)


def test_bare_exit_spaced_qualified_overmatch_fails():
    """A spaced `foo :: exit(` matches the bare-name guard: the
    guard cannot see past the space to the qualifier. Not rustfmt
    output; the gate stays conservative, and the behaviour is
    pinned here so it does not change silently."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "use std::process::exit;\nfn f() {\n    foo :: exit(1);\n}\n"},
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr


def test_use_without_semicolon_at_eof_binds():
    """A `use` at end of file without a trailing `;` still binds:
    the join pass ends the statement at EOF."""
    proc = _run_full_src(
        CLEAN_MANIFEST,
        {"lib.rs": "fn f() {\n    exit(1);\n}\nuse std::process::exit"},
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr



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
