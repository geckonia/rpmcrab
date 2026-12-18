#!/usr/bin/env python3
"""Tests for scripts/check-narration-comments.py.

Each case builds a synthetic git repository, commits a base tree,
then applies the change under test and runs the gate against the
base commit. A violation exits 1 and names file and line; a clean
change exits 0; an unusable base exits 2.

Run:  python3 scripts/test_check_narration_comments.py
"""

import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(HERE, "check-narration-comments.py")

GIT_ENV = {
    **os.environ,
    "GIT_AUTHOR_NAME": "Gate Test",
    "GIT_AUTHOR_EMAIL": "gate@example.invalid",
    "GIT_COMMITTER_NAME": "Gate Test",
    "GIT_COMMITTER_EMAIL": "gate@example.invalid",
    "GIT_CONFIG_NOSYSTEM": "1",
    "HOME": tempfile.gettempdir(),
}


def _git(repo, *args):
    proc = subprocess.run(
        ["git", "-C", repo, *args],
        capture_output=True, text=True, env=GIT_ENV,
    )
    assert proc.returncode == 0, (args, proc.stdout, proc.stderr)
    return proc.stdout.strip()


def _write(repo, files):
    for rel, content in files.items():
        path = os.path.join(repo, rel)
        if content is None:
            if os.path.exists(path):
                os.remove(path)
            continue
        os.makedirs(os.path.dirname(path) or repo, exist_ok=True)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(content)


def _run(base_files, head_files, commit=True, base_arg="BASE", extra_args=()):
    """Gate a synthetic change; return the process.

    ``base_files`` is committed first. ``head_files`` is then written
    over it (a value of None deletes the file) and committed unless
    ``commit`` is false, which leaves the change in the worktree.
    ``base_arg`` of "BASE" passes the base commit; None passes no
    base at all; any other value is passed verbatim.
    """
    with tempfile.TemporaryDirectory() as repo:
        _git(repo, "init", "-q", "-b", "main")
        _write(repo, base_files)
        _git(repo, "add", "-A")
        _git(repo, "commit", "-q", "-m", "base")
        base = _git(repo, "rev-parse", "HEAD")
        _write(repo, head_files)
        if commit:
            _git(repo, "add", "-A")
            _git(repo, "commit", "-q", "-m", "change")
        args = [sys.executable, SCRIPT]
        if base_arg == "BASE":
            args += ["--base", base]
        elif base_arg is not None:
            args += ["--base", base_arg]
        args += list(extra_args)
        return subprocess.run(
            args, cwd=repo, capture_output=True, text=True, env=GIT_ENV
        )


CLEAN_RS = "fn f() {}\n"


def _rs(comment):
    return {"src/lib.rs": CLEAN_RS + comment + "\n"}


def test_each_narration_shape_fails():
    """Every flagged category fails in a Rust line comment."""
    comments = [
        "// The deny check is red on purpose.",
        "// Failing on purpose until the crate is published.",
        "// CI stays red until upstream publishes the fix.",
        "// The check is red because the dependency is missing.",
        "// Pin the old version until geectl is released.",
        "// Keep the git pin until the fix lands upstream.",
        "// Switch to the registry version once it is published.",
        "// Remove this pin when the new release is merged.",
        "// Waiting for the upstream fix to merge.",
        "// Blocked on the crate publishing a release.",
        "// The registry version is not yet published.",
        "// Use the old parser for now.",
        "// Keep both paths for the time being.",
        "// An interim pin on the old version.",
        "// A stopgap for the missing release.",
        "// A temporary fix for the missing release.",
        "// This pin is temporary.",
        "// Temporarily disable the deny check.",
        "// A workaround until the crate is published.",
        "// A temporary workaround for the parser.",
        "// The previous round added this guard.",
        "// Per the review, this stays.",
        "// As discussed, keep the old path.",
        "// The reviewer asked for this branch.",
        "// Do not merge this branch.",
        "// This will be removed once upstream merges the fix.",
    ]
    body = "".join(f"{comment}\nfn item_{i}() {{}}\n"
                   for i, comment in enumerate(comments))
    proc = _run({"src/lib.rs": CLEAN_RS}, {"src/lib.rs": CLEAN_RS + body})
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for i, comment in enumerate(comments):
        assert f"src/lib.rs:{2 + 2 * i}:" in proc.stderr, (comment, proc.stderr)


def test_current_fact_comments_pass():
    """Comments stating current behaviour pass, including words that
    only narrate in a process context."""
    comments = [
        "// The value is staged in a sibling temporary file.",
        "// A temporary directory holds the extraction.",
        "// The scrutinee temporary lives until the end of the block.",
        "// Skip words with digits adjacent (digit tokenizing workaround).",
        "// The checksum no longer comes over the wire.",
        "// A missing token used to fail inside checkout.",
        "// The parser previously accepted a bare name.",
        "// Entries are line-anchored on purpose: a bare pattern matches prose.",
        "// The level follows the ledgered W levelling in SpecCheck.toml.",
        "// Wait for the child process to exit before reading its output.",
        "// Remove the staging file once the rename succeeds.",
        "// The published checksum is verified before extraction.",
        "// It stays quiet until a sibling ships the same path.",
        "// File::create would block waiting for a reader.",
        "// The fixture is a compressed stream on purpose.",
    ]
    body = "".join(f"{comment}\nfn item_{i}() {{}}\n"
                   for i, comment in enumerate(comments))
    proc = _run({"src/lib.rs": CLEAN_RS}, {"src/lib.rs": CLEAN_RS + body})
    assert proc.returncode == 0, (proc.stdout, proc.stderr)


def test_strings_and_prose_pass():
    """The same words in string literals and Markdown prose pass:
    only comments are scanned."""
    files = {
        "src/lib.rs": 'fn f() { let s = "red on purpose for now"; }\n',
        "tool.py": 'MSG = "temporary fix, remove once published"\n',
        "tool.sh": 'echo "interim workaround for now"\n',
        "data.toml": 'note = "TEMPORARY APPROVAL ONLY"\n',
        "README.md": "The check is red on purpose for now.\n",
        "notes.txt": "interim workaround until published\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 0, (proc.stdout, proc.stderr)


def test_comment_syntaxes_fail():
    """Hash, block, doc and HTML comments are all scanned."""
    files = {
        "tool.py": "# Use the old parser for now.\n",
        "tool.sh": "# An interim pin.\n",
        "ci.yml": "# CI stays red until the release is published.\n",
        "data.toml": "# A temporary fix.\n",
        "Makefile": "# Remove this once the fix is merged.\n",
        "src/lib.rs": "/* A temporary workaround. */\nfn f() {}\n",
        "src/doc.rs": "/// Keep both paths for now.\npub fn g() {}\n",
        "README.md": "<!-- Do not merge this section. -->\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in files:
        assert f"{path}:1:" in proc.stderr, (path, proc.stderr)


def test_hash_inside_strings_and_urls_passes():
    """A hash inside a string or a URL fragment is not a comment."""
    files = {
        "tool.py": 'URL = "https://example.invalid/a#for-now"\n',
        "ci.yml": "url: https://example.invalid/a#temporary-fix\n",
        "tool.sh": 'echo "${#args} interim"\n',
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 0, (proc.stdout, proc.stderr)


def test_trailing_comment_fails():
    """A narration comment after code on the same line fails."""
    proc = _run(
        {"src/lib.rs": CLEAN_RS},
        {"src/lib.rs": "fn f() {} // keep the old path for now\n"},
    )
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    assert "src/lib.rs:1:" in proc.stderr, proc.stderr


def test_multiline_comment_phrase_fails():
    """A phrase split across consecutive comment lines fails, and
    the reported line is an added line of the block."""
    proc = _run(
        {"src/lib.rs": CLEAN_RS},
        {"src/lib.rs": CLEAN_RS + "// The check is red on\n// purpose here.\n"},
    )
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    assert "src/lib.rs:2:" in proc.stderr, proc.stderr


def test_added_line_completing_existing_comment_fails():
    """An added line that completes a phrase begun in an unchanged
    comment line fails."""
    proc = _run(
        {"src/lib.rs": "// The check is red on\nfn f() {}\n"},
        {"src/lib.rs": "// The check is red on\n// purpose here.\nfn f() {}\n"},
    )
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    assert "src/lib.rs:2:" in proc.stderr, proc.stderr


def test_preexisting_comment_passes():
    """Narration already in the base tree passes when the change
    does not touch it: the gate scans the diff, not the tree."""
    base = {"src/lib.rs": "// Use the old parser for now.\nfn f() {}\n"}
    head = {"src/lib.rs": "// Use the old parser for now.\nfn f() { g(); }\n"}
    proc = _run(base, head)
    assert proc.returncode == 0, (proc.stdout, proc.stderr)


def test_deleted_comment_passes():
    """Deleting a narration comment passes."""
    base = {"src/lib.rs": "// Use the old parser for now.\nfn f() {}\n"}
    proc = _run(base, {"src/lib.rs": CLEAN_RS})
    assert proc.returncode == 0, (proc.stdout, proc.stderr)


def test_worktree_and_untracked_changes_fail():
    """Uncommitted edits and untracked files are scanned, so the
    local gate sees a change before it is committed."""
    proc = _run(
        {"src/lib.rs": CLEAN_RS},
        {"src/lib.rs": CLEAN_RS + "// An interim pin.\n"},
        commit=False,
    )
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    proc = _run(
        {"src/lib.rs": CLEAN_RS},
        {"src/new.rs": "// An interim pin.\n"},
        commit=False,
    )
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    assert "src/new.rs:1:" in proc.stderr, proc.stderr


def test_default_base_uses_local_main():
    """With no base argument, a branch is diffed against the local
    main branch when no remote main exists."""
    with tempfile.TemporaryDirectory() as repo:
        _git(repo, "init", "-q", "-b", "main")
        _write(repo, {"src/lib.rs": CLEAN_RS})
        _git(repo, "add", "-A")
        _git(repo, "commit", "-q", "-m", "base")
        _git(repo, "checkout", "-q", "-b", "change")
        _write(repo, _rs("// An interim pin."))
        _git(repo, "add", "-A")
        _git(repo, "commit", "-q", "-m", "change")
        proc = subprocess.run(
            [sys.executable, SCRIPT],
            cwd=repo, capture_output=True, text=True, env=GIT_ENV,
        )
        assert proc.returncode == 1, (proc.stdout, proc.stderr)


def test_unusable_base_fails_closed():
    """A base that does not resolve exits 2 instead of passing."""
    proc = _run(
        {"src/lib.rs": CLEAN_RS},
        _rs("// A clean comment."),
        base_arg="no-such-ref",
    )
    assert proc.returncode == 2, (proc.stdout, proc.stderr)


def test_clean_change_passes():
    """A change with no added comments passes."""
    proc = _run({"src/lib.rs": CLEAN_RS}, {"src/lib.rs": "fn f() { g(); }\n"})
    assert proc.returncode == 0, (proc.stdout, proc.stderr)
    assert "ok" in proc.stdout, proc.stdout


def test_staged_comment_removed_in_worktree_fails():
    """A narration comment in the index fails even when the
    worktree copy no longer carries it."""
    with tempfile.TemporaryDirectory() as repo:
        _git(repo, "init", "-q", "-b", "main")
        _write(repo, {"src/lib.rs": CLEAN_RS})
        _git(repo, "add", "-A")
        _git(repo, "commit", "-q", "-m", "base")
        base = _git(repo, "rev-parse", "HEAD")
        _write(repo, _rs("// An interim pin."))
        _git(repo, "add", "-A")
        _write(repo, {"src/lib.rs": CLEAN_RS})
        proc = subprocess.run(
            [sys.executable, SCRIPT, "--base", base],
            cwd=repo, capture_output=True, text=True, env=GIT_ENV,
        )
        assert proc.returncode == 1, (proc.stdout, proc.stderr)


def test_committed_comment_with_unstaged_shift_fails():
    """An unstaged insertion above a committed narration comment
    does not move it out of the gate."""
    with tempfile.TemporaryDirectory() as repo:
        _git(repo, "init", "-q", "-b", "main")
        _write(repo, {"src/lib.rs": CLEAN_RS})
        _git(repo, "add", "-A")
        _git(repo, "commit", "-q", "-m", "base")
        base = _git(repo, "rev-parse", "HEAD")
        _write(repo, _rs("// An interim pin."))
        _git(repo, "add", "-A")
        _git(repo, "commit", "-q", "-m", "change")
        _write(repo, {"src/lib.rs": "// Header.\n" + CLEAN_RS
                      + "// An interim pin.\n"})
        proc = subprocess.run(
            [sys.executable, SCRIPT, "--base", base],
            cwd=repo, capture_output=True, text=True, env=GIT_ENV,
        )
        assert proc.returncode == 1, (proc.stdout, proc.stderr)


def test_renamed_file_with_added_comment_fails():
    """A rename plus an added narration comment fails at the new
    path; the pre-existing comment in the renamed file passes."""
    with tempfile.TemporaryDirectory() as repo:
        _git(repo, "init", "-q", "-b", "main")
        _write(repo, {"src/old.rs": "// Use the old parser for now.\n"
                      + CLEAN_RS})
        _git(repo, "add", "-A")
        _git(repo, "commit", "-q", "-m", "base")
        base = _git(repo, "rev-parse", "HEAD")
        _git(repo, "mv", "src/old.rs", "src/new.rs")
        _write(repo, {"src/new.rs": "// Use the old parser for now.\n"
                      + CLEAN_RS + "// An interim pin.\n"})
        _git(repo, "add", "-A")
        _git(repo, "commit", "-q", "-m", "change")
        proc = subprocess.run(
            [sys.executable, SCRIPT, "--base", base],
            cwd=repo, capture_output=True, text=True, env=GIT_ENV,
        )
        assert proc.returncode == 1, (proc.stdout, proc.stderr)
        assert "src/new.rs:3:" in proc.stderr, proc.stderr
        assert "src/new.rs:1:" not in proc.stderr, proc.stderr


def test_literal_bodies_pass():
    """Comment markers inside raw strings, triple-quoted strings,
    heredoc bodies and Markdown fences are not comments."""
    files = {
        "src/lib.rs": 'fn f() { let s = r#"// for now"#; let c = \'/\'; }\n',
        "tool.py": 'MSG = """\n# interim fix\n"""\n',
        "tool.sh": "cat <<EOF\n# interim fix\nEOF\n",
        "data.toml": 'note = """\n# interim fix\n"""\n',
        "README.md": "```\n<!-- interim fix -->\n```\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 0, (proc.stdout, proc.stderr)


def test_herestring_comments_fail():
    """A here-string is not a heredoc: comments after it are scanned."""
    files = {
        "tool.sh": (
            'read -r value <<< "hello"\n'
            "# Use the old parser for now.\n"
            'echo "$value"\n'
            "# A temporary fix.\n"
        ),
        "nospace.sh": 'read -r value <<<"hello"\n# An interim pin.\n',
        "single.sh": "read -r value <<<'hello'\n# An interim pin.\n",
        "bare.sh": "read -r value <<<hello\n# An interim pin.\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for location in ("tool.sh:2:", "tool.sh:4:", "nospace.sh:2:",
                     "single.sh:2:", "bare.sh:2:"):
        assert location in proc.stderr, (location, proc.stderr)


def test_heredoc_delimiter_forms():
    """The full delimiter word ends the body, in each quoted form."""
    files = {
        "dash.sh": "cat <<EOF-1\n# interim fix\nEOF-1\n# for now\n",
        "dot.sh": "cat <<EOF.txt\n# interim fix\nEOF.txt\n# for now\n",
        "escaped.sh": "cat <<\\EOF\n# interim fix\nEOF\n# for now\n",
        "partial.sh": "cat <<E'O'F\n# interim fix\nEOF\n# for now\n",
        "digits.sh": "cat <<123\n# interim fix\n123\n# for now\n",
        "tabs.sh": "cat <<-EOF\n# interim fix\n\tEOF\n# for now\n",
        "exact.sh": (
            "cat <<EOF\n# interim fix\n  EOF\n# interim fix\n"
            "EOF\n# for now\n"
        ),
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in files:
        line = 6 if path == "exact.sh" else 4
        assert f"{path}:{line}:" in proc.stderr, (path, proc.stderr)
        assert f"{path}:2:" not in proc.stderr, (path, proc.stderr)


def test_arithmetic_shift_comments_fail():
    """A shift operator is not a heredoc opener."""
    files = {
        "expansion.sh": "echo $((a<<b))\n# for now\n",
        "spaced.sh": "echo $((a << b))\n# for now\n",
        "command.sh": "(( a << b ))\n# for now\n",
        "loop.sh": "for ((i=0; i<1<<n; i++)); do echo $i; done\n# for now\n",
        "subscript.sh": "echo ${a[b<<c]}\n# for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in files:
        assert f"{path}:2:" in proc.stderr, (path, proc.stderr)


def test_quoted_command_substitution_heredoc():
    """A heredoc inside a quoted command substitution has a body."""
    files = {
        "tool.sh": (
            'value="$(cat <<EOF\n'
            "# interim fix\n"
            "EOF\n"
            ')"\n'
            "# for now\n"
        ),
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    assert "tool.sh:5:" in proc.stderr, proc.stderr
    assert "tool.sh:2:" not in proc.stderr, proc.stderr


def test_fish_has_no_heredoc():
    """Fish comments after a redirection are scanned."""
    files = {"tool.fish": "echo x <<EOF\n# for now\n"}
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    assert "tool.fish:2:" in proc.stderr, proc.stderr


def test_js_ts_and_go_strings():
    """Single-quoted and template strings are not comments."""
    files = {
        "clean.js": "const example = '// for now';\n",
        "template.js": "const example = `one \\` // for now`;\n",
        "trailing.js": "const example = '// for now'; // temporary fix\n",
        "interp.js": "const x = `a ${'// for now'} c`; // temporary fix\n",
        "interp-comment.js": "const x = `a ${/* for now */ b} c`;\n",
        "raw.go": "package p\nvar s = `// for now`\n// temporary fix\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    assert "clean.js" not in proc.stderr, proc.stderr
    assert "template.js" not in proc.stderr, proc.stderr
    assert "trailing.js:1:" in proc.stderr, proc.stderr
    assert "interp.js:1:" in proc.stderr, proc.stderr
    assert "interp-comment.js:1:" in proc.stderr, proc.stderr
    assert "raw.go:3:" in proc.stderr, proc.stderr
    assert "raw.go:2:" not in proc.stderr, proc.stderr


def test_nested_block_comment_fails():
    """Rust block comments nest: text after the inner close is
    still comment text."""
    proc = _run(
        {"src/lib.rs": CLEAN_RS},
        {"src/lib.rs": "/* outer /* inner */ keep for now */\n" + CLEAN_RS},
    )
    assert proc.returncode == 1, (proc.stdout, proc.stderr)


def test_more_narration_shapes_fail():
    """Sentence-split and release-noun shapes fail too."""
    comments = [
        "// This check is intentionally red.",
        "// Keep the pin until upstream fixes the parser.",
        "// Remove the pin after the next release.",
        "// The pin stays until the next release.",
        "// On the pre-fix code this strip fired.",
        "// The level is temporary W, pending #702.",
        "// Finding 1: the value must be consumed.",
    ]
    body = "".join(f"{comment}\nfn item_{i}() {{}}\n"
                   for i, comment in enumerate(comments))
    proc = _run({"src/lib.rs": CLEAN_RS}, {"src/lib.rs": CLEAN_RS + body})
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for i, comment in enumerate(comments):
        assert f"src/lib.rs:{2 + 2 * i}:" in proc.stderr, (comment, proc.stderr)


def test_subscript_and_extglob_shift_comments_fail():
    """A shift in an assignment subscript or extglob pattern is
    not a heredoc opener."""
    files = {
        "subscript.sh": "a[1<<2]=x\n# for now\n",
        "append.sh": "a[1<<2]+=x\n# for now\n",
        "array.sh": "a=([1<<2]=x [5]=y)\n# for now\n",
        "extglob.sh": "echo @(a<<b) ?(c<<d) +(e<<f) *(g<<h) !(i<<j)\n"
                      "# for now\n",
        "cond.sh": "[[ $x == @(a<<b) ]]\n# for now\n",
        "case.sh": "case $x in @(a<<b)) echo hi;; esac\n# for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in files:
        assert f"{path}:2:" in proc.stderr, (path, proc.stderr)


def test_heredoc_delimiter_expansion_words():
    """An expansion span in the delimiter word is literal text,
    an empty quoted word is the empty delimiter, and a
    continuation joins the word."""
    files = {
        "cmdsub.sh": "cat <<$(echo EOF)\n# interim fix\nEOF\n"
                     "$(echo EOF)\n# for now\n",
        "arith.sh": "cat <<$((1))\n# interim fix\n$((1))\n# for now\n",
        "backtick.sh": "cat <<`echo EOF`\n# interim fix\n"
                       "`echo EOF`\n# for now\n",
        "empty.sh": 'cat <<""\n# interim fix\n\n# for now\n',
        "continuation.sh": "cat <<EO\\\nF\n# interim fix\nEOF\n"
                           "# for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path, line in (("cmdsub.sh", 5), ("arith.sh", 4),
                       ("backtick.sh", 4), ("empty.sh", 4),
                       ("continuation.sh", 5)):
        assert f"{path}:{line}:" in proc.stderr, (path, proc.stderr)
        assert f"{path}:2:" not in proc.stderr, (path, proc.stderr)
        assert f"{path}:3:" not in proc.stderr, (path, proc.stderr)


def test_nested_subshell_and_time_arith():
    """A nested subshell heredoc has a body; a shift after a
    ``time`` prefix is arithmetic."""
    files = {
        "nested.sh": "((cat <<EOF); (cat))\n# interim fix\nEOF\n"
                     "# for now\n",
        "pipe.sh": "((cat <<EOF) | (cat))\n# interim fix\nEOF\n"
                   "# for now\n",
        "time.sh": "time -p ((a=1<<2))\n# for now\n",
        "timedash.sh": "time -- ((a=1<<2))\n# for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path, line in (("nested.sh", 4), ("pipe.sh", 4),
                       ("time.sh", 2), ("timedash.sh", 2)):
        assert f"{path}:{line}:" in proc.stderr, (path, proc.stderr)
    assert "nested.sh:2:" not in proc.stderr, proc.stderr
    assert "pipe.sh:2:" not in proc.stderr, proc.stderr


def test_backtick_heredoc_and_escaped_dollar():
    """A heredoc in a backtick substitution has a body, and an
    escaped dollar opens a plain single-quoted string."""
    files = {
        "quoted.sh": 'echo "`cat <<EOF\nsay "hi\n# interim fix\n'
                     'EOF\n`"\n# for now\n',
        "bare.sh": "echo `cat <<EOF\nsay \"hi\n# interim fix\n"
                   "EOF\n`\n# for now\n",
        "escaped.sh": "echo \\$'a\\' # for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    assert "quoted.sh:6:" in proc.stderr, proc.stderr
    assert "quoted.sh:3:" not in proc.stderr, proc.stderr
    assert "bare.sh:6:" in proc.stderr, proc.stderr
    assert "bare.sh:3:" not in proc.stderr, proc.stderr
    assert "escaped.sh:1:" in proc.stderr, proc.stderr


def test_jsx_text_and_regex_literals():
    """An apostrophe in JSX text opens no string, and quotes or
    braces inside a regex literal move no frame."""
    files = {
        "text.jsx": "let e = <p>don't stop</p>; // for now\n",
        "attr.jsx": "let e = <p title='// for now'>x</p>;\n",
        "expr.jsx": "let e = <p>{/* for now */}x</p>;\n",
        "regex.js": "let r = /'/; // for now\n",
        "regex2.js": 'let r = /["`]/; // for now\n',
        "template.js": "let s = `${/}/.test(x) /* for now */}`;\n",
        "division.js": "let q = a / b / c; // for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in ("text.jsx", "expr.jsx", "regex.js", "regex2.js",
                 "template.js", "division.js"):
        assert f"{path}:1:" in proc.stderr, (path, proc.stderr)
    assert "attr.jsx" not in proc.stderr, proc.stderr


def test_extglob_heredoc_delimiter():
    """An extglob span in the delimiter word is literal text."""
    files = {
        "at.sh": "cat <<@(EOF)\n# interim fix\n@(EOF)\n# for now\n",
        "question.sh": "cat <<?(EOF)\n# interim fix\n?(EOF)\n"
                       "# for now\n",
        "suffix.sh": "cat <<EOF@(x)\n# interim fix\nEOF@(x)\n"
                     "# for now\n",
        "quoted.sh": 'cat <<"E"@(OF)\n# interim fix\nE@(OF)\n'
                     "# for now\n",
        "nested.sh": "cat <<@(a@(b))\n# interim fix\n@(a@(b))\n"
                     "# for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in files:
        assert f"{path}:4:" in proc.stderr, (path, proc.stderr)
        assert f"{path}:2:" not in proc.stderr, (path, proc.stderr)


def test_subscript_assignment_position():
    """A subscript shift is an assignment only in assignment
    position; in argument position the shift opens a heredoc
    whose body is literal."""
    heredoc = {
        "echo.sh": "echo a[1<<2]=x\n# interim fix\n2]=x\n# for now\n",
        "declare.sh": "declare a[1<<2]=x\n# interim fix\n2]=x\n"
                      "# for now\n",
        "local.sh": "f() { local a[1<<2]=x\n# interim fix\n2]=x\n"
                    "# for now\n}\n",
        "value.sh": "x=a[1<<2]=y\n# interim fix\n2]=y\n# for now\n",
        "redir.sh": "FOO=1 >/tmp/x a[1<<2]=x\n# interim fix\n2]=x\n"
                    "# for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, heredoc)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in heredoc:
        assert f"{path}:4:" in proc.stderr, (path, proc.stderr)
        assert f"{path}:2:" not in proc.stderr, (path, proc.stderr)
    assignment = {
        "plain.sh": "a[1<<2]=x\n# for now\n",
        "sequence.sh": "FOO=1 a[1<<2]=x b[1<<2]=y\n# for now\n",
        "redir-first.sh": ">/tmp/x a[1<<2]=x\n# for now\n",
        "then.sh": "if true; then a[1<<2]=x; fi\n# for now\n",
        "case.sh": "case x in x) a[1<<2]=x;; esac\n# for now\n",
        "cmdsub.sh": "echo $(a[1<<2]=x)\n# for now\n",
        "time.sh": "time -p a[1<<2]=x\n# for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, assignment)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in assignment:
        assert f"{path}:2:" in proc.stderr, (path, proc.stderr)


def test_js_division_after_value():
    """Division after a regex or JSX value, or after a
    keyword-named property, is division, not a regex or tag."""
    files = {
        "regex.js": "let n = /x/ / 2; // for now\n",
        "property.js": "let n = a.return / b; // for now\n",
        "optional.js": "let n = a?.case / b; // for now\n",
        "template.js": "let s = `${/x/ / 2}`; // for now\n",
        "jsx.jsx": "let n = <p/> / 2; // for now\n",
        "element.jsx": "let n = <p>x</p> / 2; // for now\n",
        "compare.jsx": "let n = a.return <p> 1; // for now\n",
        "comment.js": "let n = /x/ /* c */ / 2; // for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in files:
        assert f"{path}:1:" in proc.stderr, (path, proc.stderr)


def test_jsx_text_in_js_files():
    """JSX text in a .js file opens no string at an apostrophe."""
    files = {
        "text.js": "let e = <p>don't stop</p>; // for now\n",
        "attr.js": "let e = <p title='x'>don't</p>; // for now\n",
        "cast.ts": "let x = <string>y; // for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path in files:
        assert f"{path}:1:" in proc.stderr, (path, proc.stderr)


def test_claimed_language_literals():
    """Nested block comments, text blocks, Ruby and Perl block
    comments and end markers, and continued strings lex as
    their languages define them."""
    files = {
        "nested.kt": "/* outer /* inner */ for now */\n",
        "nested.swift": "/* outer /* inner */ for now */\n",
        "Text.java": 'String s = """\n// interim fix\n""";\n'
                     "// for now\n",
        "raw.kt": 'val s = """\n// interim fix\n"""\n// for now\n',
        "raw.swift": 'let s = #"""\n// interim fix\n"""#\n'
                     "// for now\n",
        "raw.cpp": 'auto s = R"delim(\n// interim fix\n)delim";\n'
                   "// for now\n",
        "block.rb": "=begin\nfor now\n=end\n# temporary fix\n",
        "pod.pl": "=pod\nfor now\n=cut\n# temporary fix\n",
        "heredoc.rb": "puts <<~EOS\n# interim fix\nEOS\n# for now\n",
        "heredoc.pl": "print <<EOF;\n# interim fix\nEOF\n# for now\n",
        "continued.py": 's = "abc\\\n# interim fix"\n# for now\n',
        "regex.awk": "/a # interim fix/ { print }\n# for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, files)
    assert proc.returncode == 1, (proc.stdout, proc.stderr)
    for path, line in (("nested.kt", 1), ("nested.swift", 1),
                       ("Text.java", 4), ("raw.kt", 4),
                       ("raw.swift", 4), ("raw.cpp", 4),
                       ("block.rb", 2), ("pod.pl", 2),
                       ("heredoc.rb", 4), ("heredoc.pl", 4),
                       ("continued.py", 3), ("regex.awk", 2)):
        assert f"{path}:{line}:" in proc.stderr, (path, proc.stderr)
    ended = {
        "end.rb": "puts 1\n__END__\n# for now\n",
        "end.pl": "print 1;\n__END__\n# for now\n",
        "data.pl": "print 1;\n__DATA__\n# for now\n",
    }
    proc = _run({"src/lib.rs": CLEAN_RS}, ended)
    assert proc.returncode == 0, (proc.stdout, proc.stderr)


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
        except Exception as e:
            failed += 1
            print(f"FAIL {t.__name__}: unexpected {type(e).__name__}: {e}")
        else:
            print(f"ok {t.__name__}")
    print(f"{len(tests) - failed}/{len(tests)} passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
