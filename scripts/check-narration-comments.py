#!/usr/bin/env python3
"""Narration-comment gate: added comments state current fact.

The gate diffs a base revision against HEAD (plus the worktree and
untracked files, so a change is checked before it is committed) and
scans the comment text on added lines. String literals, Markdown
prose and other non-comment text are not scanned, and narration
already present in the base tree is not scanned either: only the
diff is gated. Process state belongs in the pull-request
description, where it stays accurate as the change moves.

Usage: check-narration-comments.py [--base REV] [--head REV]
  --base defaults to the first of origin/main, upstream/main and
  main that resolves; CI passes the pull-request base commit.
  Exit 0 is clean, 1 names each offending file and line, and 2 is
  an unusable revision or a git failure. The gate fails closed: a
  base that does not resolve never passes vacuously.
"""

import argparse
import os
import re
import subprocess
import sys

# Each pattern names one narration shape. Matching runs on comment
# text only, and several shapes need their process context, so a
# word naming a file, a directory or a tokenizing detail passes.
PATTERNS = [
    ("red-on-purpose", r"\b(?:red|failing|fails?|broken)\s+on\s+purpose\b"),
    ("red-on-purpose", r"\bintentionally\s+(?:red|failing|broken)\b"),
    ("red-on-purpose", r"\b(?:red|failing|broken)\s+intentionally\b"),
    ("ci-state", r"\b(?:ci|check|gate|build|job|workflow)\s+(?:is|stays|remains)\s+(?:red|failing|broken)\b"),
    ("ci-state", r"\b(?:stays|remains|stay|remain)\s+red\b"),
    ("ci-state", r"\bred\s+until\b"),
    ("until-published", r"\buntil\b[^.;]{0,80}?\b(?:published|publishes|released|releases|merged|merges|lands?|landed|upstream)\b"),
    ("until-published", r"\buntil\b[^.;]{0,80}?\b(?:next|new)\s+release\b"),
    ("until-published", r"\buntil\b[^.;]{0,80}?crates\.io\b"),
    ("release-action", r"\b(?:once|when|after)\b[^.;]{0,80}?\b(?:published|publishes|released|releases|merged|merges|lands?|landed|(?:next|new)\s+release)\b[^.;]{0,80}?\b(?:remove|delete|drop|revert|replace|switch|restore|re-enable)\b"),
    ("release-action", r"\b(?:remove|delete|drop|revert|replace|switch|restore|re-enable)\b[^.;]{0,80}?\b(?:once|when|after)\b[^.;]{0,80}?\b(?:published|publishes|released|releases|merged|merges|lands?|landed|(?:next|new)\s+release)\b"),
    ("waiting-on-release", r"\bwaiting\s+(?:for|on)\b[^.;]{0,80}?\b(?:publish\w*|release\w*|merge\w*|upstream)\b"),
    ("waiting-on-release", r"\bwaiting\s+(?:for|on)\b[^.;]{0,80}?\b(?:fix|change|pr|pull\s+request)\b[^.;]{0,40}?\bland\w*\b"),
    ("waiting-on-release", r"\bblocked\s+on\b[^.;]{0,80}?\b(?:publish\w*|release\w*|merge\w*|land\w*)\b"),
    ("waiting-on-release", r"\bnot\s+yet\s+(?:published|released|merged)\b"),
    ("waiting-on-release", r"\bnot\s+yet\s+available\s+on\s+crates\.io\b"),
    ("for-now", r"\bfor\s+now\b"),
    ("for-now", r"\bfor\s+the\s+time\s+being\b"),
    ("for-now", r"\bin\s+the\s+meantime\b"),
    ("for-now", r"\bfor\s+the\s+moment\b"),
    ("interim", r"\binterim\b"),
    ("interim", r"\bstopgap\b"),
    ("interim", r"\bband-aid\b"),
    ("temporary", r"\btemporary\s+(?:fix|hack|workaround|solution|measure|pin|dependency|dep|version|level|levelling|leveling|state|exception|exemption|allowance|skip|disable|downgrade|override|placeholder|stub|red|failure)\b"),
    ("temporary", r"\b(?:is|are|was|were|remains|stays)\s+temporary\b"),
    ("temporary", r"\btemporary\s+until\b"),
    ("temporary", r"\btemporarily\s+(?:disable|skip|allow|pin|use|using|keep|set|downgrade|override|lower|raise|suppress|level)\b"),
    ("workaround", r"\bworkaround\b[^.;]{0,60}?\b(?:until|for\s+now|temporary|interim)\b"),
    ("workaround", r"\b(?:until|for\s+now)\b[^.;]{0,60}?\bworkaround\b"),
    ("process-story", r"\b(?:previous|earlier|prior)\s+(?:round|review)\b"),
    ("process-story", r"\b(?:fix|review)\s+round\b"),
    ("process-story", r"\bper\s+(?:the\s+)?review\b"),
    ("process-story", r"\bas\s+discussed\b"),
    ("process-story", r"\breviewer\s+(?:asked|said|requested|wanted)\b"),
    ("process-story", r"\bdo\s+not\s+merge\b"),
    ("process-story", r"\bnot\s+ready\s+(?:to|for)\s+merge\b"),
    ("process-story", r"\bwill\s+be\s+(?:removed|deleted|dropped|replaced|reverted)\s+(?:once|when|after)\b"),
    ("process-story", r"\bpre-fix\b"),
    ("process-story", r"\bpre/post-fix\b"),
    ("process-story", r"\bpost-fix\b"),
    ("process-story", r"\bchanges-requested\b"),
    ("process-story", r"\bpending\s+#\d+\b"),
]
COMPILED = [(label, re.compile(pat, re.IGNORECASE)) for label, pat in PATTERNS]
COMPILED.append(("process-story", re.compile(r"\bCR\d+\b")))
COMPILED.append(("process-story", re.compile(r"^\s*Finding\s+\d+\s*:")))
COMPILED.append(("process-story", re.compile(r"\bOCR\s+NO-GO\b")))
COMPILED.append(("temporary", re.compile(r"\b(?:temporary|TEMPORARY|temporarily)\s+(?:W|E|I)\b")))

SLASH_EXTS = {
    ".rs", ".c", ".h", ".cpp", ".cc", ".cxx", ".hpp", ".hh",
    ".js", ".jsx", ".ts", ".tsx", ".java", ".go", ".swift", ".kt",
}
HASH_EXTS = {
    ".py", ".sh", ".bash", ".zsh", ".fish", ".yml", ".yaml",
    ".toml", ".spec", ".awk", ".rb", ".pl", ".pm",
}
HASH_NAMES = {"Makefile", "Dockerfile", "CODEOWNERS", ".gitignore", ".gitattributes"}
HTML_EXTS = {".md", ".markdown", ".html", ".htm", ".xml", ".svg"}


def comment_kind(path):
    """The comment syntax for a path, or None when it has none here."""
    name = os.path.basename(path)
    ext = os.path.splitext(name)[1].lower()
    if ext in SLASH_EXTS:
        return "slash"
    if ext in HTML_EXTS:
        return "html"
    if name in HASH_NAMES or ext in HASH_EXTS:
        if ext == ".py":
            return "python"
        if ext in {".sh", ".bash", ".zsh"}:
            return "shell"
        if ext == ".fish":
            return "fish"
        if ext in {".yml", ".yaml"}:
            return "yaml"
        if ext == ".toml":
            return "toml"
        if name == "Makefile":
            return "make"
        return "hash"
    return None


def _add(comments, line, text):
    comments.setdefault(line, []).append(text)


_JS_KEYWORDS_REGEX = {
    "return", "case", "typeof", "instanceof", "in", "of", "new",
    "delete", "void", "yield", "await", "else", "do", "throw",
}


def _sig_before(line, i, last_sig):
    """(char, word) of the significant token before ``i`` in JS/TS.

    The lookback stays on the line; a line with no significant
    character before ``i`` falls back to the previous line's last
    significant token, so a regex or string opening a continuation
    line is judged by the operator or keyword that precedes it.
    """
    prefix = line[:i].rstrip(" \t")
    if not prefix:
        return last_sig
    char = prefix[-1]
    if char in "+-" and len(prefix) > 1 and prefix[-2] == char:
        before = _sig_before(prefix[:-2], len(prefix[:-2]), (None, None))
        if not _expression_position(before):
            return '"', None
    if char.isalnum() or char in "_$":
        word = re.search(r"[A-Za-z_$][A-Za-z0-9_$]*$", prefix)
        return char, word.group(0) if word else None
    return char, None


def _expression_position(sig):
    """Whether a JS/TS value (string, regex, JSX element) may open
    after the significant token ``sig``. After a value token the
    same characters are division, comparison or JSX text."""
    char, word = sig
    if char is None:
        return True
    if word is not None:
        return word in _JS_KEYWORDS_REGEX
    if char.isdigit():
        return False
    return char not in ")]}'\"`"


def _regex_at(line, i):
    """End index of the regex literal at ``i``, or None.

    Escapes and character classes are tracked, so a quote,
    backtick or brace inside the pattern is pattern text. A
    pattern unterminated on the line is not a regex literal:
    regex literals carry no unescaped newline.
    """
    j = i + 1
    n = len(line)
    in_class = False
    while j < n:
        char = line[j]
        if char == "\\":
            j += 2
            continue
        if char == "[":
            in_class = True
        elif char == "]":
            in_class = False
        elif char == "/" and not in_class:
            j += 1
            while j < n and line[j].isalpha():
                j += 1
            return j
        j += 1
    return None


def extract_slash(text, path):
    """Comment text per line for slash-comment languages.

    String, raw-string, char and template literals are tracked so a
    comment marker inside one is not a comment. Block comments nest
    in Rust and only there. Single quotes open a string in JS/TS
    and a char literal elsewhere; a backtick opens a template
    literal in JS/TS, with ``${...}`` interpolation tracked, and a
    raw string in Go. In JS/TS a regex literal is lexed where a
    value may open, so quotes and braces inside it move nothing,
    and JSX/TSX tag and text regions are tracked, so an apostrophe
    in element text opens no string and comment markers in text
    are text.
    """
    ext = os.path.splitext(path)[1].lower()
    nested = ext == ".rs"
    multiline_string = ext == ".rs"
    js_ts = ext in {".js", ".jsx", ".ts", ".tsx"}
    jsx = ext in {".jsx", ".tsx"}
    comments = {}
    depth = 0
    string = None
    raw_hashes = None
    template_depths = []
    # JSX regions: "tag" inside <...>, "text" between > and the
    # closing tag, and ["expr", depth] for a {...} container in a
    # tag or text region, where normal code resumes.
    jsx_stack = []
    last_sig = (None, None)
    lines = text.split("\n")
    for lineno, line in enumerate(lines, 1):
        i = 0
        n = len(line)
        while i < n:
            if raw_hashes is not None:
                if line[i] == '"':
                    j = i + 1
                    while j < n and line[j] == "#":
                        j += 1
                    if j - i - 1 == raw_hashes:
                        raw_hashes = None
                        i = j
                        continue
                i += 1
                continue
            if string is not None:
                if string == "`" and js_ts and line.startswith("${", i):
                    template_depths.append(1)
                    string = None
                    i += 2
                    continue
                if line[i] == "\\" and not (string == "`" and ext == ".go"):
                    i += 2
                    continue
                if line[i] == string:
                    string = None
                    last_sig = ('"', None)
                i += 1
                continue
            if depth > 0:
                if line.startswith("/*", i):
                    if nested:
                        depth += 1
                    _add(comments, lineno, "")
                    i += 2
                    continue
                if line.startswith("*/", i):
                    depth -= 1
                    i += 2
                    continue
                start = i
                while i < n and not line.startswith("/*", i) \
                        and not line.startswith("*/", i):
                    i += 1
                _add(comments, lineno, line[start:i])
                continue
            jsx_top = jsx_stack[-1] if jsx_stack else None
            if jsx_top == "text":
                if line.startswith("</", i):
                    close = line.find(">", i)
                    jsx_stack.pop()
                    last_sig = ('"', None)
                    i = n if close == -1 else close + 1
                    continue
                if line[i] == "<" and i + 1 < n \
                        and (line[i + 1].isalpha() or line[i + 1] == ">"):
                    jsx_stack.append("tag")
                    i += 1
                    continue
                if line[i] == "{":
                    jsx_stack.append(["expr", 1])
                    i += 1
                    continue
                i += 1
                continue
            if jsx_top == "tag":
                if line.startswith("//", i):
                    _add(comments, lineno, line[i + 2:])
                    i = n
                    continue
                if line.startswith("/*", i):
                    depth = 1
                    _add(comments, lineno, "")
                    i += 2
                    continue
                if line[i] in "'\"`":
                    string = line[i]
                    i += 1
                    continue
                if line[i] == "{":
                    jsx_stack.append(["expr", 1])
                    i += 1
                    continue
                if line.startswith("/>", i):
                    jsx_stack.pop()
                    last_sig = ('"', None)
                    i += 2
                    continue
                if line[i] == ">":
                    jsx_stack[-1] = "text"
                    i += 1
                    continue
                i += 1
                continue
            if line.startswith("//", i):
                _add(comments, lineno, line[i + 2:])
                i = n
                continue
            if line.startswith("/*", i):
                depth = 1
                _add(comments, lineno, "")
                i += 2
                continue
            raw = re.match(r"(?:br|r)(#+)\"", line[i:]) if ext == ".rs" else None
            if raw and (i == 0 or not (line[i - 1].isalnum() or line[i - 1] == "_")):
                raw_hashes = len(raw.group(1))
                i += raw.end()
                continue
            if jsx and line[i] == "<" and i + 1 < n \
                    and (line[i + 1].isalpha() or line[i + 1] == ">") \
                    and _expression_position(_sig_before(line, i, last_sig)):
                # A TSX generic parameter list <T,> or <T extends
                # ...> is not an element.
                head = line[i + 1:line.find(">", i)] if ">" in line[i:] else ""
                if ext != ".tsx" or ("," not in head
                                     and " extends " not in head):
                    jsx_stack.append("tag")
                    i += 1
                    continue
            if js_ts and line[i] == "/" \
                    and _expression_position(_sig_before(line, i, last_sig)):
                end = _regex_at(line, i)
                if end is not None:
                    last_sig = ('"', None)
                    i = end
                    continue
            if line[i] == '"' or (js_ts and line[i] in "'`") \
                    or (ext == ".go" and line[i] == "`"):
                if jsx and not _expression_position(
                        _sig_before(line, i, last_sig)):
                    i += 1
                    continue
                string = line[i]
                i += 1
                continue
            if line[i] == "'":
                char = re.match(r"'(?:\\(?:u\{[0-9a-fA-F_]+\}|x[0-9a-fA-F]{2}|.)|[^'\\])'", line[i:])
                if char:
                    i += char.end()
                    continue
            if isinstance(jsx_top, list) and line[i] in "{}":
                jsx_top[1] += 1 if line[i] == "{" else -1
                if jsx_top[1] == 0:
                    jsx_stack.pop()
                i += 1
                continue
            if template_depths and line[i] in "{}":
                template_depths[-1] += 1 if line[i] == "{" else -1
                if template_depths[-1] == 0:
                    template_depths.pop()
                    string = "`"
            if not line[i].isspace():
                last_sig = _sig_before(line, i + 1, last_sig)
            i += 1
        if string is not None and string != "`" and not multiline_string \
                and not line.endswith("\\"):
            string = None
    return comments


def _hash_starts(line, i, kind):
    """Whether the hash at ``i`` opens a comment in this syntax."""
    if kind in {"python", "toml", "make"}:
        return i == 0 or line[i - 1] != "\\"
    return i == 0 or line[i - 1] in " \t;|&()"


_ANSI_ESCAPES = {
    "a": "\a", "b": "\b", "e": "\x1b", "E": "\x1b", "f": "\f",
    "n": "\n", "r": "\r", "t": "\t", "v": "\v", "\\": "\\",
    "'": "'", '"': '"', "?": "?",
}


def _scan_delim_word(line, j, state=None):
    """Scan a heredoc delimiter word from ``j`` on ``line``.

    Returns (status, delimiter, end, state). Status "done" means
    the word ended at ``end`` and ``delimiter`` is the terminator
    line: quotes and backslash escapes are removed, ANSI-C
    escapes are decoded, and an expansion span (``$(...)``,
    ``${...}``, ``$[...]``, backticks) is literal text, spaces
    included, exactly as the terminator must spell it. Status
    "continue" means the line ended inside the word (a
    backslash-newline continuation or an unterminated quote or
    span); ``state`` resumes the scan on the next line. Status
    "none" means no word stands here. An empty quoted word is a
    word: its delimiter is the empty line.
    """
    if state is None:
        # Stack of [mode, depth]; modes are bare, sq, dq, ansi,
        # backtick, paren, brace and bracket. The delimiter text
        # and whether any word part has been seen ride along.
        state = [[["bare", 0]], "", False]
    stack, delim, saw = state
    n = len(line)
    while j < n:
        mode = stack[-1][0]
        char = line[j]
        literal = any(frame[0] in {"paren", "brace", "bracket",
                                   "backtick"} for frame in stack)
        if mode == "bare" and not literal:
            if char in " \t;|&<>()":
                break
            if char == "\\":
                if j + 1 >= n:
                    return "continue", delim, n, [stack, delim, saw]
                delim += line[j + 1]
                saw = True
                j += 2
                continue
            if char == "'":
                stack.append(["sq", 0])
                saw = True
                j += 1
                continue
            if char == '"':
                stack.append(["dq", 0])
                saw = True
                j += 1
                continue
            if char == "`":
                stack.append(["backtick", 0])
                delim += char
                saw = True
                j += 1
                continue
            if char == "$" and j + 1 < n and line[j + 1] in "'\"({[":
                nxt = line[j + 1]
                if nxt == "'":
                    stack.append(["ansi", 0])
                elif nxt == '"':
                    stack.append(["dq", 0])
                elif nxt == "(":
                    stack.append(["paren", 1])
                    delim += "$("
                elif nxt == "{":
                    stack.append(["brace", 1])
                    delim += "${"
                else:
                    stack.append(["bracket", 1])
                    delim += "$["
                saw = True
                j += 2
                continue
            delim += char
            saw = True
            j += 1
            continue
        if mode == "sq":
            if char == "'":
                stack.pop()
                if literal:
                    delim += char
            else:
                delim += char
            j += 1
            continue
        if mode == "ansi":
            if char == "'":
                stack.pop()
                j += 1
                continue
            if char == "\\" and j + 1 < n:
                nxt = line[j + 1]
                if nxt in _ANSI_ESCAPES:
                    delim += _ANSI_ESCAPES[nxt]
                    j += 2
                    continue
                if nxt == "x":
                    digits = re.match(r"[0-9a-fA-F]{1,2}", line[j + 2:])
                    if digits:
                        delim += chr(int(digits.group(0), 16))
                        j += 2 + len(digits.group(0))
                        continue
                if nxt in "uU":
                    width = 4 if nxt == "u" else 8
                    digits = re.match(r"[0-9a-fA-F]{1,%d}" % width,
                                      line[j + 2:])
                    if digits:
                        delim += chr(int(digits.group(0), 16))
                        j += 2 + len(digits.group(0))
                        continue
                if nxt in "01234567":
                    digits = re.match(r"[0-7]{1,3}", line[j + 1:])
                    delim += chr(int(digits.group(0), 8) & 0xFF)
                    j += 1 + len(digits.group(0))
                    continue
                if nxt == "c" and j + 2 < n:
                    delim += chr(ord(line[j + 2].upper()) & 0x1F)
                    j += 3
                    continue
                delim += "\\" + nxt
                j += 2
                continue
            delim += char
            j += 1
            continue
        if mode == "dq":
            if char == '"':
                stack.pop()
                if literal:
                    delim += char
                j += 1
                continue
            if char == "\\":
                if j + 1 >= n:
                    return "continue", delim, n, [stack, delim, saw]
                nxt = line[j + 1]
                if literal:
                    delim += char + nxt
                elif nxt in '$`"\\':
                    delim += nxt
                else:
                    delim += char + nxt
                j += 2
                continue
            if char == "$" and j + 1 < n and line[j + 1] in "({[":
                nxt = line[j + 1]
                stack.append([{"(": "paren", "{": "brace",
                               "[": "bracket"}[nxt], 1])
                delim += "$" + nxt
                j += 2
                continue
            if char == "`":
                stack.append(["backtick", 0])
                delim += char
                j += 1
                continue
            delim += char
            j += 1
            continue
        if mode == "backtick":
            delim += char
            if char == "\\" and j + 1 < n:
                delim += line[j + 1]
                j += 2
                continue
            if char == "`":
                stack.pop()
            j += 1
            continue
        # paren, brace and bracket spans: literal source text,
        # with quotes tracked so a bracket inside one moves no
        # depth, and nested expansions pushed as their own spans.
        if char == "\\":
            if j + 1 >= n:
                return "continue", delim, n, [stack, delim, saw]
            delim += char + line[j + 1]
            j += 2
            continue
        if char == "'":
            stack.append(["sq", 0])
            delim += char
            j += 1
            continue
        if char == '"':
            stack.append(["dq", 0])
            delim += char
            j += 1
            continue
        if char == "`":
            stack.append(["backtick", 0])
            delim += char
            j += 1
            continue
        if char == "$" and j + 1 < n and line[j + 1] in "({[":
            nxt = line[j + 1]
            stack.append([{"(": "paren", "{": "brace",
                           "[": "bracket"}[nxt], 1])
            delim += "$" + nxt
            j += 2
            continue
        opener, closer = {"paren": "()", "brace": "{}",
                          "bracket": "[]"}[mode]
        delim += char
        if char == opener:
            stack[-1][1] += 1
        elif char == closer:
            stack[-1][1] -= 1
            if stack[-1][1] == 0:
                stack.pop()
        j += 1
    if len(stack) == 1 and stack[0][0] == "bare":
        if saw:
            return "done", delim, j, None
        return "none", delim, j, None
    # The line ended inside a quote or span. The newline is part
    # of the delimiter text there, except that a trailing
    # backslash in a span or double quote is a continuation and
    # was handled in the scan above.
    return "continue", delim + "\n", n, [stack, delim + "\n", saw]


def _heredoc_at(line, i):
    """(delimiter, strip_tabs, end, state) for a heredoc at ``i``.

    ``state`` is None when the delimiter word is complete on the
    line; otherwise it resumes the word scan on the next line
    and ``delimiter`` is the text scanned so far. None means no
    delimiter word stands after the operator.
    """
    j = i + 2
    strip_tabs = j < len(line) and line[j] == "-"
    if strip_tabs:
        j += 1
    while j < len(line) and line[j] in " \t":
        j += 1
    if j >= len(line):
        return None
    status, delim, end, state = _scan_delim_word(line, j)
    if status == "none":
        return None
    return delim, strip_tabs, end, state


def _arith_command_at(line, i, following):
    """Whether ``((`` at ``i`` opens an arithmetic command.

    A nested subshell spells the same two characters. The
    arithmetic reading holds only when the parenthesis depth
    returns to the opening pair through an adjacent ``))``:
    a depth drop to one subshell level followed by anything
    else (a separator, a pipe, a spaced close) is nested
    subshells, and a semicolon at the expression level is a
    subshell separator outside a ``for`` header. Command
    position is required: a keyword, a separator, or a
    ``time`` prefix with its ``-p``/``--`` flags.
    """
    prefix = line[:i].rstrip()
    arith_for = False
    if prefix:
        word = re.search(r"([A-Za-z_]+)$", prefix)
        time_prefix = re.search(
            r"(?:^|[\s;|&({!])time(?:\s+(?:-p|--))+$", prefix)
        if time_prefix:
            pass
        elif word and word.group(1) in {
                "for", "if", "while", "until", "elif",
                "then", "do", "else", "time", "coproc"}:
            arith_for = word.group(1) == "for"
        elif prefix[-1] not in ";|&({!)}":
            return False
    text = line[i + 2:] + following
    depth = 2
    quote = None
    j = 0
    while j < len(text):
        char = text[j]
        if quote is not None:
            if char == "\\" and quote == '"':
                j += 2
                continue
            if char == quote:
                quote = None
            j += 1
            continue
        if char == "\\":
            j += 2
            continue
        if char in "'\"":
            quote = char
            j += 1
            continue
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 1:
                return j + 1 < len(text) and text[j + 1] == ")"
            if depth == 0:
                return True
        elif char == ";" and depth <= 2 and not arith_for:
            return False
        elif char == "\n" and depth == 1:
            return False
        j += 1
    return True


def _subscript_at(line, i):
    """End of the ``[...]`` subscript opening at ``i``, or None.

    The subscript is an assignment subscript when the closing
    bracket is followed by ``=`` or ``+=``; brackets and quotes
    inside it nest.
    """
    depth = 0
    quote = None
    j = i
    while j < len(line):
        char = line[j]
        if quote is not None:
            if char == "\\" and quote == '"':
                j += 2
                continue
            if char == quote:
                quote = None
            j += 1
            continue
        if char == "\\":
            j += 2
            continue
        if char in "'\"":
            quote = char
        elif char == "[":
            depth += 1
        elif char == "]":
            depth -= 1
            if depth == 0:
                rest = line[j + 1:]
                if rest.startswith("=") or rest.startswith("+="):
                    return j + 1
                return None
        j += 1
    return None


def extract_hash(text, kind):
    """Comment text per line for hash-comment languages.

    Quoted strings are tracked per syntax; shell heredoc bodies and
    Python triple-quoted strings carry no comments. A hash inside a
    string, a URL fragment or a shell length expansion is not a
    comment opener. In shell syntax a here-string (``<<<``) and an
    arithmetic shift (``$((a<<b))``, ``${a[b<<c]}``, a bare
    assignment subscript, an extglob pattern) are not heredoc
    openers, a heredoc body ends only on its exact delimiter
    line, tab-stripped for ``<<-``, and the body starts after the
    command line completes: a continuation, an unclosed quote or
    a substitution opened after the operator defers it.
    """
    comments = {}
    string = None
    triple = False
    raw = False
    heredocs = []
    # Shell expansion contexts: [kind, depth, resume_quote]. The
    # kind is arith, arith-bracket, param, param-paren, cmdsub,
    # backtick, subscript, extglob or array; a shift or hash
    # inside arith, param, subscript and extglob frames is
    # expansion or pattern syntax, not a heredoc opener or a
    # comment. resume_quote is the double quote an expansion
    # inside a quoted string returns to when its frame closes.
    frames = []
    pending_delim = None
    continuation = False
    lines = text.split("\n")
    for lineno, line in enumerate(lines, 1):
        start_i = 0
        if pending_delim is not None:
            strip_tabs, state = pending_delim
            status, delim, end, state = _scan_delim_word(line, 0, state)
            if status == "continue":
                pending_delim = (strip_tabs, state)
                continue
            pending_delim = None
            heredocs.append([delim, strip_tabs, len(frames),
                             string is not None])
            start_i = end
        elif heredocs:
            delim, strip_tabs, barrier_frames, barrier_string = heredocs[0]
            deferred = continuation or len(frames) > barrier_frames \
                or (string is not None and not barrier_string)
            if not deferred:
                probe = line.lstrip("\t") if strip_tabs else line
                if probe == delim:
                    heredocs.pop(0)
                continue
        continuation = False
        i = start_i
        n = len(line)
        while i < n:
            if string is not None:
                if triple:
                    if line.startswith(string * 3, i) and (raw or i == 0 or line[i - 1] != "\\"):
                        string = None
                        triple = False
                        i += 3
                        continue
                    i += 1
                    continue
                if kind == "shell" and string == '"' and line[i] == "`":
                    frames.append(["backtick", 1, '"'])
                    string = None
                    raw = False
                    i += 1
                    continue
                if kind == "shell" and string == '"' and line[i] == "$" \
                        and i + 1 < n and line[i + 1] in "({[":
                    if line.startswith("$((", i):
                        frames.append(["arith", 2, '"'])
                        i += 3
                    elif line.startswith("$[", i):
                        frames.append(["arith-bracket", 1, '"'])
                        i += 2
                    elif line.startswith("$(", i):
                        frames.append(["cmdsub", 1, '"'])
                        i += 2
                    else:
                        frames.append(["param", 1, '"'])
                        i += 2
                    string = None
                    raw = False
                    continue
                if line[i] == "\\" and not raw and (
                        string == '"' or kind in {"shell", "fish", "python"}):
                    if i + 1 >= n and kind == "shell":
                        continuation = True
                    i += 2
                    continue
                if line[i] == string:
                    if kind == "yaml" and string == "'" and line.startswith("''", i):
                        i += 2
                        continue
                    string = None
                i += 1
                continue
            top = frames[-1][0] if frames else None
            if kind in {"shell", "fish"} and line[i] == "\\":
                if i + 1 >= n:
                    if kind == "shell":
                        continuation = True
                    i += 1
                else:
                    i += 2
                continue
            if kind == "shell":
                if top != "extglob":
                    if line.startswith("$((", i):
                        frames.append(["arith", 2, None])
                        i += 3
                        continue
                    if line.startswith("$[", i):
                        frames.append(["arith-bracket", 1, None])
                        i += 2
                        continue
                    if line.startswith("$(", i):
                        frames.append(["cmdsub", 1, None])
                        i += 2
                        continue
                    if line.startswith("${", i):
                        frames.append(["param", 1, None])
                        i += 2
                        continue
                if line[i] == "`" and top not in {
                        "arith", "arith-bracket", "extglob"}:
                    if top == "backtick":
                        resume = frames.pop()[2]
                        if resume is not None:
                            string = resume
                            raw = False
                    else:
                        frames.append(["backtick", 1, None])
                    i += 1
                    continue
                if line[i] in "@?+*!" and i + 1 < n and line[i + 1] == "(" \
                        and top not in {"arith", "arith-bracket",
                                        "param", "param-paren"} \
                        and not (line[i] == "!" and line.startswith("!((", i)):
                    if top == "extglob":
                        frames[-1][1] += 1
                    else:
                        frames.append(["extglob", 1, None])
                    i += 2
                    continue
                if top not in {"arith", "arith-bracket", "param",
                               "param-paren", "subscript", "extglob",
                               "array"}:
                    if line.startswith("((", i):
                        following = "\n" + "\n".join(
                            lines[lineno:lineno + 5])
                        if _arith_command_at(line, i, following):
                            frames.append(["arith", 2, None])
                            i += 2
                            continue
                    if line.startswith("<<<", i):
                        i += 3
                        continue
                    if line.startswith("<<", i):
                        heredoc = _heredoc_at(line, i)
                        if heredoc is not None:
                            delim, strip_tabs, end, state = heredoc
                            if state is not None:
                                pending_delim = (strip_tabs, state)
                            else:
                                heredocs.append(
                                    [delim, strip_tabs, len(frames),
                                     string is not None])
                            i = end
                        else:
                            i += 2
                        continue
                    assign = re.match(
                        r"[A-Za-z_][A-Za-z0-9_]*(\[)", line[i:])
                    if assign and (i == 0 or line[i - 1] not in
                                   "$abcdefghijklmnopqrstuvwxyz"
                                   "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
                                   "0123456789_") \
                            and _subscript_at(line, i + assign.start(1)):
                        frames.append(["subscript", 1, None])
                        i += assign.start(1) + 1
                        continue
                if top == "array" and line[i] == "[" \
                        and (i == 0 or line[i - 1] in " \t(") \
                        and _subscript_at(line, i):
                    frames.append(["subscript", 1, None])
                    i += 1
                    continue
                if line[i] == "(" and top not in {
                        "arith", "param", "param-paren", "extglob",
                        "subscript", "array"} \
                        and re.search(r"(?:[A-Za-z_][A-Za-z0-9_]*|\])"
                                      r"\+?=$", line[:i]):
                    frames.append(["array", 1, None])
                    i += 1
                    continue
            if line[i] == "#" and top not in {
                    "arith", "arith-bracket", "param", "param-paren",
                    "subscript", "extglob"} \
                    and _hash_starts(line, i, kind):
                _add(comments, lineno, line[i + 1:])
                i = n
                continue
            if line[i] in "'\"":
                quote = line[i]
                if kind in {"python", "toml"} and line.startswith(quote * 3, i):
                    string = quote
                    triple = True
                    raw = kind == "toml" and quote == "'"
                    if kind == "python":
                        prefix = re.search(r"([A-Za-z]+)$", line[:i])
                        raw = bool(prefix and "r" in prefix.group(1).lower())
                    i += 3
                    continue
                if kind == "yaml" and i > 0 and line[i - 1] not in " \t:-[{,":
                    i += 1
                    continue
                if kind in {"hash", "make"} and i > 0 and line[i - 1].isalnum():
                    i += 1
                    continue
                string = quote
                raw = False
                if kind == "python":
                    prefix = re.search(r"([A-Za-z]+)$", line[:i])
                    raw = bool(prefix and "r" in prefix.group(1).lower())
                if kind == "shell" and quote == "'":
                    # $'...' is ANSI-C quoting, where backslash
                    # escapes apply; a plain single-quoted string
                    # keeps every character literal, and an escaped
                    # dollar opens the plain form.
                    raw = True
                    if i > 0 and line[i - 1] == "$":
                        backslashes = 0
                        k = i - 2
                        while k >= 0 and line[k] == "\\":
                            backslashes += 1
                            k -= 1
                        raw = backslashes % 2 == 1
                i += 1
                continue
            if kind == "shell":
                char = line[i]
                if char == "(":
                    if top in {"arith", "cmdsub", "param-paren",
                               "extglob", "array", "subscript"}:
                        frames[-1][1] += 1
                    elif top == "param":
                        frames.append(["param-paren", 1, None])
                    else:
                        frames.append(["cmdsub", 1, None])
                    i += 1
                    continue
                if char == ")":
                    if top in {"arith", "cmdsub", "param-paren",
                               "extglob", "array", "subscript"}:
                        frames[-1][1] -= 1
                        if frames[-1][1] == 0:
                            resume = frames.pop()[2]
                            if resume is not None:
                                string = resume
                                raw = False
                    i += 1
                    continue
                if char in "[(" and top == "subscript":
                    frames[-1][1] += 1
                    i += 1
                    continue
                if char in "])" and top == "subscript":
                    frames[-1][1] -= 1
                    if frames[-1][1] == 0:
                        frames.pop()
                    i += 1
                    continue
                if char == "{" and top == "param":
                    frames[-1][1] += 1
                    i += 1
                    continue
                if char == "}" and top == "param":
                    frames[-1][1] -= 1
                    if frames[-1][1] == 0:
                        resume = frames.pop()[2]
                        if resume is not None:
                            string = resume
                            raw = False
                    i += 1
                    continue
                if char == "[" and top == "arith-bracket":
                    frames[-1][1] += 1
                    i += 1
                    continue
                if char == "]" and top == "arith-bracket":
                    frames[-1][1] -= 1
                    if frames[-1][1] == 0:
                        resume = frames.pop()[2]
                        if resume is not None:
                            string = resume
                            raw = False
                    i += 1
                    continue
            i += 1
        if string is not None and not triple \
                and kind not in {"shell", "fish"}:
            string = None
    return comments



def extract_html(text, path):
    """HTML comment text per line; Markdown prose is not a comment.

    Fenced code blocks in Markdown are examples, not comments, and
    are skipped.
    """
    comments = {}
    inside = False
    fence = None
    markdown = os.path.splitext(path)[1].lower() in {".md", ".markdown"}
    for lineno, line in enumerate(text.split("\n"), 1):
        if markdown and not inside:
            marker = re.match(r"\s*(```+|~~~+)", line)
            if marker:
                tag = marker.group(1)[:3]
                fence = None if fence == tag else tag
                continue
            if fence:
                continue
        i = 0
        n = len(line)
        while i < n:
            if inside:
                end = line.find("-->", i)
                if end == -1:
                    _add(comments, lineno, line[i:])
                    i = n
                else:
                    _add(comments, lineno, line[i:end])
                    inside = False
                    i = end + 3
                continue
            start = line.find("<!--", i)
            if start == -1:
                i = n
                continue
            inside = True
            _add(comments, lineno, "")
            i = start + 4
    return comments


def extract_comments(path, text):
    kind = comment_kind(path)
    if kind is None:
        return {}
    if kind == "slash":
        return extract_slash(text, path)
    if kind == "html":
        return extract_html(text, path)
    return extract_hash(text, kind)


class GateError(Exception):
    pass


def git(*args, check=True):
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", *args],
        capture_output=True, text=True, errors="surrogateescape",
    )
    if check and proc.returncode != 0:
        detail = proc.stderr.strip() or proc.stdout.strip()
        raise GateError(f"git {' '.join(args)} failed: {detail}")
    return proc


def resolve(rev):
    proc = git("rev-parse", "--verify", "--quiet", f"{rev}^{{commit}}", check=False)
    if proc.returncode != 0:
        return None
    return proc.stdout.strip()


def parse_diff(diff_text, added):
    path = None
    for line in diff_text.split("\n"):
        if line.startswith("+++ "):
            target = line[4:].strip()
            if target == "/dev/null":
                path = None
            elif target.startswith("b/"):
                path = target[2:]
            elif target.startswith('"b/') and target.endswith('"'):
                path = target[3:-1].encode().decode("unicode_escape")
            else:
                path = target
            continue
        match = re.match(r"@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", line)
        if match and path is not None:
            start = int(match.group(1))
            count = int(match.group(2)) if match.group(2) is not None else 1
            for lineno in range(start, start + count):
                added.setdefault(path, set()).add(lineno)


def collect_sources(base, head, worktree):
    """Added lines grouped by the tree their line numbers refer to.

    The committed diff, the staged diff and the worktree diff are
    scanned separately, each against its own content: a narration
    comment staged and then removed in the worktree is still in
    the index, and an unstaged edit shifts line numbers away from
    the committed diff. Untracked files join the worktree source.
    """
    sources = []
    committed = {}
    parse_diff(git("diff", "--unified=0", "--no-color", "--find-renames",
                   f"{base}...{head}", "--").stdout, committed)
    sources.append((committed, "head"))
    if worktree:
        staged = {}
        parse_diff(git("diff", "--cached", "--unified=0", "--no-color",
                       "--find-renames", "HEAD", "--").stdout, staged)
        sources.append((staged, "index"))
        dirty = {}
        parse_diff(git("diff", "--unified=0", "--no-color",
                       "--find-renames", "--").stdout, dirty)
        untracked = git("ls-files", "--others", "--exclude-standard", "-z").stdout
        for path in untracked.split("\0"):
            if not path or comment_kind(path) is None:
                continue
            try:
                with open(path, "rb") as fh:
                    data = fh.read()
            except OSError:
                continue
            if b"\0" in data:
                continue
            count = len(data.decode("utf-8", "replace").splitlines())
            dirty.setdefault(path, set()).update(range(1, count + 1))
        sources.append((dirty, "disk"))
    return sources


def content_for(path, head, mode):
    if mode == "disk":
        if not os.path.isfile(path):
            return None
        with open(path, "rb") as fh:
            data = fh.read()
    else:
        rev = head if mode == "head" else ""
        proc = git("show", f"{rev}:{path}", check=False)
        if proc.returncode != 0:
            return None
        data = proc.stdout.encode("utf-8", "surrogateescape")
    if b"\0" in data:
        return None
    return data.decode("utf-8", "replace")


def scan(path, text, added_lines):
    """Violations in one file: (line, label, comment text) tuples.

    Consecutive comment lines form one block and are matched as a
    joined text, so a phrase split across lines is caught. A match
    is reported only when it overlaps an added line, at the first
    added line it overlaps, and each line is reported once.
    """
    comments = extract_comments(path, text)
    if not comments:
        return []
    violations = {}
    lines = sorted(comments)
    blocks = []
    block = [lines[0]]
    for lineno in lines[1:]:
        if lineno == block[-1] + 1:
            block.append(lineno)
        else:
            blocks.append(block)
            block = [lineno]
    blocks.append(block)
    for block in blocks:
        if not any(lineno in added_lines for lineno in block):
            continue
        segments = []
        joined = ""
        for lineno in block:
            fragment = " ".join(comments[lineno]).strip()
            start = len(joined) + (1 if joined else 0)
            joined = f"{joined} {fragment}" if joined else fragment
            segments.append((start, len(joined), lineno))
        for label, pattern in COMPILED:
            for match in pattern.finditer(joined):
                hit = None
                for start, end, lineno in segments:
                    if lineno in added_lines and match.start() < end \
                            and start < match.end():
                        hit = lineno
                        break
                if hit is not None and hit not in violations:
                    text_hit = joined[match.start():match.end()].strip()
                    violations[hit] = (hit, label, text_hit)
    return [violations[lineno] for lineno in sorted(violations)]


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Fail on narration in added comment lines.")
    parser.add_argument("--base", help="base revision to diff against")
    parser.add_argument("--head", default="HEAD", help="head revision")
    args = parser.parse_args(argv)
    try:
        if git("rev-parse", "--git-dir", check=False).returncode != 0:
            raise GateError("not inside a git repository")
        head = resolve(args.head)
        if head is None:
            raise GateError(f"head revision does not resolve: {args.head}")
        if args.base:
            base = resolve(args.base)
            if base is None:
                raise GateError(f"base revision does not resolve: {args.base}")
        else:
            base = None
            for candidate in ("origin/main", "upstream/main", "main"):
                base = resolve(candidate)
                if base is not None:
                    break
            if base is None:
                raise GateError(
                    "no base revision resolves (tried origin/main, "
                    "upstream/main, main); pass --base")
        worktree = head == resolve("HEAD")
        found = []
        seen = set()
        for added, mode in collect_sources(base, head, worktree):
            for path in sorted(added):
                if comment_kind(path) is None:
                    continue
                text = content_for(path, head, mode)
                if text is None:
                    continue
                for lineno, label, hit in scan(path, text, added[path]):
                    key = (path, lineno, label)
                    if key not in seen:
                        seen.add(key)
                        found.append((path, lineno, label, hit))
        found.sort()
    except GateError as error:
        print(f"narration-comments: {error}", file=sys.stderr)
        return 2
    if found:
        for path, lineno, label, hit in found:
            print(f"{path}:{lineno}: narration comment ({label}): {hit}",
                  file=sys.stderr)
        print("narration-comments: added comments state current fact; "
              "process state belongs in the pull-request description",
              file=sys.stderr)
        return 1
    print("narration-comments: ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
