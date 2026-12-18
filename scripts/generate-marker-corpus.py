#!/usr/bin/env python3
"""Generate the PEP 508 marker differential corpus.

The oracle is packaging 26.3.  The expected column is rpmcrab's
tri-state result in its pinned Linux environment: packaging's result,
except that a valid comparison whose semantic environment key is one
of the four unevaluated keys is false.  Invalid syntax and undefined
comparisons remain invalid in both columns.
"""

from __future__ import annotations

import json
import sys
import warnings
from itertools import product

# The corpus contains deliberately unknown escapes; packaging's
# literal evaluation warns about them on stderr.
warnings.filterwarnings("ignore", category=SyntaxWarning)

import packaging
from packaging._parser import Value, Variable, parse_marker
from packaging.markers import (
    UndefinedComparison,
    _eval_op,
    _normalize,
    _normalize_extra_values,
)

if packaging.__version__ != "26.3":
    raise SystemExit(f"packaging 26.3 required, found {packaging.__version__}")

ENV = {
    "extra": "",
    "implementation_name": "cpython",
    "implementation_version": "3.12.0",
    "os_name": "posix",
    "platform_machine": "x86_64",
    "platform_python_implementation": "CPython",
    "platform_release": "6.0.0",
    "platform_system": "Linux",
    "platform_version": "#1",
    "python_full_version": "3.12.0",
    "python_version": "3.12",
    "sys_platform": "linux",
}
UNEVALUATED = {
    "implementation_version",
    "platform_release",
    "platform_version",
    "python_full_version",
}
KEYS = list(ENV)
ALIASES = [
    "os.name",
    "sys.platform",
    "platform.version",
    "platform.machine",
    "platform.python_implementation",
    "python_implementation",
]
SET_KEYS = ["extras", "dependency_groups"]
OPS = ["==", "!=", "<", "<=", ">", ">=", "~=", "===", "in", "not in"]

rows: list[tuple[str, str, str]] = []
seen: set[str] = set()


def add(label: str, klass: str, marker: str) -> None:
    if marker not in seen:
        seen.add(marker)
        rows.append((label, klass, marker))


def q(value: str, quote: str = "'") -> str:
    return f"{quote}{value}{quote}"


# Every core case named by plusky in rounds -5 through -9, plus the
# valid controls from those reviews.  Generated rows below cover the
# sibling space around each class.
PLUSKY = [
    ("plusky-6401833728-missed-1", "python_version == '3.12' or python_full_version == python_version"),
    ("plusky-6401833728-missed-2", "python_version == '3.12' or platform_release == sys_platform"),
    ("plusky-6401833728-spurious-1", "python_verison == '3.9'"),
    ("plusky-6401833728-spurious-2", "sys_platfrom == 'win32'"),
    ("plusky-6403297782-missed-1", "'linux' == 'sys_platform'"),
    ("plusky-6403297782-missed-2", "python_version == '3.12' or 'darwin' == 'sys_platform'"),
    ("plusky-6403297782-missed-3", "python_version == '3.12' or '3.12' == 'python_version'"),
    ("plusky-6403297782-spurious-1", "python_version == '3.12' or python_version === 'bad;value'"),
    ("plusky-6403297782-spurious-2", "python_version == '3.12' or python_version === 'bad)'"),
    ("plusky-6403297782-spurious-3", "python_version == '3.12' or python_full_version ~= 'bad'"),
    ("plusky-6403297782-spurious-4", "true"),
    ("plusky-6403297782-spurious-5", "python_version == '3.12' or false"),
    ("plusky-6404293800-invalid-1", "python_version == '3.12' or platform_version ~= '3.12'"),
    ("plusky-6404293800-invalid-2", "python_version == '3.12' or platform_version === '3.12'"),
    ("plusky-6404293800-invalid-3", "python_version == '3.12' or '3.12' ~= platform_version"),
    ("plusky-6404293800-invalid-4", "python_version == '3.12' or '3.12' === 'platform_version'"),
    ("plusky-6404293800-control-1", "python_version == '3.12' or platform_release ~= '3.12'"),
    ("plusky-6404293800-control-2", "python_version == '3.12' or python_full_version ~= '3.12'"),
    ("plusky-6405197909-spurious-1", "python_version == '3.12' or python_full_version ==not"),
    ("plusky-6405197909-spurious-2", "python_version == '3.12' or python_full_version ==in"),
    ("plusky-6405197909-spurious-3", "python_version == '3.12' or in==platform_version"),
    ("plusky-6405197909-missed-1", r"python_version == '3.\x312'"),
    ("plusky-6405197909-missed-2", r"sys_platform == 'lin\x75x'"),
    ("plusky-6405197909-spurious-4", r"python_version != '3.\x312'"),
    ("plusky-6406395138-spurious-1", "sys_platform not inpython_version"),
    ("plusky-6406395138-spurious-2", "python_version not insys_platform"),
    ("plusky-6406395138-spurious-3", "python_version == '3.12' or sys_platform not inplatform_version"),
    ("plusky-6406395138-spurious-4", "python_version\u00a0== '3.12'"),
    ("plusky-6406395138-spurious-5", "python_version == '3.12' or python_version\u00a0== 'x'"),
    ("plusky-6406395138-control-1", "sys_platform not in'win32'"),
    ("plusky-6406395138-control-2", "sys_platform not in sys_platform"),
    ("plusky-6406395138-control-3", "python_version\t== '3.12'"),
]
for label, marker in PLUSKY:
    add(label, "plusky", marker)

LITERALS = [
    "",
    "linux",
    "Linux",
    "posix",
    "x86_64",
    "CPython",
    "cpython",
    "3.12",
    "3.12.0",
    "3.10",
    "3.13",
    "3.*",
    "3.12.*",
    "6.0.0",
    "#1",
    "bad",
    "bad;value",
    "bad)",
    "3.12 ",
    " 3.12",
    "3. 12",
    "3_12",
    "3.12+foo",
    "1!3.12",
    "3",
    "in",
    "not",
    "extra",
    "python_version",
    "sys_platform",
    "lin",
    "linux-x",
    # Numeric components beyond u64: packaging compares
    # arbitrary-precision integers.
    "99999999999999999999999999",
    "3.99999999999999999999999999",
    "18446744073709551616",
    "99999999999999999999999999!3.12",
    "3.12a99999999999999999999999999",
    "3.12.post99999999999999999999999999",
    "3.12+99999999999999999999999999",
]

# Canonical keys x operators x literal pool x operand orientation.
for key, op, literal in product(KEYS, OPS, LITERALS):
    add("-", "key-op-literal", f"{key} {op} {q(literal)}")
    add("-", "literal-op-key", f"{q(literal)} {op} {key}")
    add("-", "literal-op-quoted-key", f"{q(literal)} {op} {q(key)}")
    add("-", "quoted-key-op-literal", f"{q(key)} {op} {q(literal)}")

# The environment-equal literal for every key, in both quote styles.
for key, op in product(KEYS, OPS):
    for quote in ("'", '"'):
        add("-", "key-op-env-literal", f"{key} {op} {q(ENV[key], quote)}")
        add("-", "env-literal-op-key", f"{q(ENV[key], quote)} {op} {key}")
        add("-", "env-literal-op-quoted-key", f"{q(ENV[key], quote)} {op} {q(key, quote)}")

# Variable/variable and key-name literal forms: packaging resolves
# only the semantic key; the other variable contributes its name.
for left, op, right in product(KEYS, OPS, KEYS):
    add("-", "var-op-var", f"{left} {op} {right}")
    add("-", "var-op-quoted-var-name", f"{left} {op} {q(right)}")
    add("-", "quoted-var-name-op-var", f"{q(left)} {op} {right}")
    add("-", "quoted-var-name-op-quoted-var-name", f"{q(left)} {op} {q(right)}")

# Legacy aliases and set-valued keys accepted by packaging's grammar.
for alias, op, literal in product(ALIASES, OPS, ["linux", "posix", "x86_64", "CPython", "#1", "bad", "3.12", ""]):
    add("-", "legacy-alias", f"{alias} {op} {q(literal)}")
    add("-", "legacy-alias-reversed", f"{q(literal)} {op} {alias}")
    add("-", "legacy-alias-quoted", f"{q(literal)} {op} {q(alias)}")
for key, op, literal in product(SET_KEYS, OPS, ["", "test", "Test_Name", "linux", "3.12"]):
    add("-", "set-key", f"{key} {op} {q(literal)}")
    add("-", "set-key-reversed", f"{q(literal)} {op} {key}")
    add("-", "set-key-quoted", f"{q(literal)} {op} {q(key)}")

# Extra-name canonicalisation (PEP 685) and extra operand forms.
for literal in ["", "test", "Test", "test_name", "test-name", "test.name", "TEST__NAME", "a'b", "a;b"]:
    for op in OPS:
        add("-", "extra-canonicalisation", f"extra {op} {q(literal)}")
        add("-", "extra-canonicalisation-reversed", f"{q(literal)} {op} extra")
        add("-", "extra-canonicalisation-quoted", f"{q(literal)} {op} 'extra'")

# Unknown and lookalike bare names in every operand position.
UNKNOWN = [
    "foo",
    "python_verison",
    "sys_platfrom",
    "PYTHON_VERSION",
    "extra2",
    "extras2",
    "dependency_group",
    "platform-release",
    "xpython_version",
    "myextra",
    "true",
    "false",
    "and",
    "or",
    "in",
    "not",
]
for unknown, op in product(UNKNOWN, OPS):
    add("-", "unknown-bare", f"{unknown} {op} 'linux'")
    add("-", "unknown-bare-reversed", f"'linux' {op} {unknown}")
    add("-", "unknown-bare-var", f"{unknown} {op} sys_platform")
    add("-", "unknown-bare-var-reversed", f"sys_platform {op} {unknown}")

# Keyword operands, glued and spaced, beside evaluated, unevaluated
# and extra keys.
for key in ["python_version", "python_full_version", "platform_version", "sys_platform", "extra"]:
    for keyword in ["in", "not", "and", "or", "true", "false"]:
        add("-", "keyword-operand", f"{key} =={keyword}")
        add("-", "keyword-operand", f"{key} == {keyword}")
        add("-", "keyword-operand", f"{keyword}=={key}")
        add("-", "keyword-operand", f"{keyword} == {key}")
        add("-", "keyword-operand-or", f"python_version == '3.12' or {key} =={keyword}")

# Operator spellings and malformed atoms.
BAD_OPS = ["=", "== =", "<>", "=<", "=>", "~", "!", "====", "!==", "not in in", "in in", "notin", "not-in"]
for op in BAD_OPS:
    add("-", "bad-operator", f"sys_platform {op} 'linux'")
    add("-", "bad-operator", f"'linux' {op} sys_platform")
for marker in [
    "",
    " ",
    "sys_platform",
    "'linux'",
    "sys_platform ==",
    "== 'linux'",
    "sys_platform 'linux'",
    "sys_platform == linux",
    "sys_platform == 'linux' extra",
    "extra sys_platform == 'linux'",
    "sys_platform == 'linux'; python_version == '3.12'",
    "sys_platform == 'linux', python_version == '3.12'",
    "[sys_platform == 'linux']",
    "sys_platform == ['linux']",
    "sys_platform == ('linux')",
    "(sys_platform == 'linux'",
    "sys_platform == 'linux')",
    "()",
    "( )",
    "((sys_platform == 'linux'))",
    "not sys_platform == 'linux'",
    "not (sys_platform == 'linux')",
    "not(sys_platform == 'linux')",
    "sys_platform == 'linux' and",
    "and sys_platform == 'linux'",
    "sys_platform == 'linux' or",
    "or sys_platform == 'linux'",
    "sys_platform == 'linux' and or python_version == '3.12'",
    "sys_platform == 'linux' xor python_version == '3.12'",
    "sys_platform == 'linux' AND python_version == '3.12'",
    "sys_platform == 'linux' OR python_version == '3.12'",
    "sys_platform == 'linux'and python_version == '3.12'",
    "sys_platform == 'linux' andpython_version == '3.12'",
    "sys_platform == 'linux'andpython_version == '3.12'",
    "sys_platform=='linux'and(python_version=='3.12')",
    "sys_platform == \"linux'",
    "sys_platform == 'linux\"",
    "sys_platform == 'linux",
    'sys_platform == "linux',
    "sys_platform == ''linux''",
    "sys_platform == 'lin' 'ux'",
    r"sys_platform == 'lin\'ux'",
    r'sys_platform == "lin\"ux"',
    "sys_platform == 'lin\nux'",
    "sys_platform == 'lin\rux'",
    "sys_platform == 'lin\\\nux'",
    "sys_platform == 'lin\\\r\nux'",
    "sys_platform == 'lin\\\rux'",
    # A literal NUL inside a quoted string is invalid; the
    # escaped form is a value.
    "sys_platform != 'lin\0ux'",
    "sys_platform == 'lin\0ux'",
    "'lin\0ux' == sys_platform",
    "extra == 'te\0st'",
    "python_version == '3.12' or sys_platform != 'lin\0ux'",
]:
    add("-", "malformed", marker)

# Whitespace: packaging's WS token is space/tab only.
for ws in ["", " ", "  ", "\t", " \t ", "\n", "\r", "\x0b", "\x0c"]:
    add("-", "whitespace", f"{ws}sys_platform{ws}=={ws}'linux'{ws}")
    add("-", "whitespace", f"{ws}sys_platform{ws}in{ws}'linux'{ws}")
    add("-", "whitespace", f"{ws}'linux'{ws}in{ws}sys_platform{ws}")
    add("-", "whitespace", f"sys_platform{ws}not{ws}in{ws}'win32'")
    add("-", "whitespace", f"(sys_platform == 'linux'){ws}and{ws}(python_version == '3.12')")
for marker in [
    "sys_platform in'linux'",
    "sys_platform not in'linux'",
    "'linux'in sys_platform",
    "'linux'not in sys_platform",
    "sys_platform not  in 'win32'",
    "sys_platform not\tin 'win32'",
    "sys_platform not\nin 'win32'",
    "sys_platform notin 'win32'",
]:
    add("-", "whitespace", marker)

# Keyword-boundary glue: a keyword operator or connective fused
# to a following word is not that keyword, in every position.
for marker in [
    "sys_platform inpython_version",
    "python_version insys_platform",
    "sys_platform inextra",
    "extra not inextra",
    "sys_platform not inextra",
    "sys_platform notin 'win32'",
    "sys_platform == 'linux' andpython_version == '3.12'",
    "sys_platform == 'win32' orpython_version == '3.12'",
    "sys_platform == 'linux' andsys_platform == 'linux'",
    "sys_platform == 'win32' orsys_platform == 'linux'",
    "(sys_platform == 'linux')andpython_version == '3.12'",
    "python_version == '3.12' or sys_platform inplatform_version",
    "python_version == '3.12' and sys_platform not inplatform_version",
    "notsys_platform == 'linux'",
    "sys_platform == 'linux' andnot python_version == '3.12'",
    # Valid glue controls: a quote is a word boundary.
    "sys_platform in'linux'",
    "'linux'in sys_platform",
    "sys_platform not in'win32'",
    "'win32'not in sys_platform",
    "sys_platform=='linux'and python_version=='3.12'",
    "sys_platform=='win32'or python_version=='3.12'",
]:
    add("-", "keyword-glue", marker)

# Unicode whitespace between tokens: packaging's WS token is
# space/tab only, so every other whitespace codepoint is a
# syntax error in every inter-token gap.
for ws in [
    "\u00a0", "\u1680", "\u2000", "\u2001", "\u2002", "\u2003",
    "\u2004", "\u2005", "\u2006", "\u2007", "\u2008", "\u2009",
    "\u200a", "\u202f", "\u205f", "\u3000", "\u2028", "\u2029",
    "\u0085", "\ufeff",
]:
    add("-", "unicode-whitespace", f"python_version{ws}== '3.12'")
    add("-", "unicode-whitespace", f"python_version =={ws}'3.12'")
    add("-", "unicode-whitespace", f"{ws}python_version == '3.12'")
    add("-", "unicode-whitespace", f"python_version == '3.12'{ws}")
    add("-", "unicode-whitespace", f"sys_platform{ws}in 'linux'")
    add("-", "unicode-whitespace", f"sys_platform not{ws}in 'win32'")
    add("-", "unicode-whitespace", f"sys_platform not in{ws}'win32'")
    add("-", "unicode-whitespace", f"sys_platform == 'linux'{ws}and python_version == '3.12'")
    add("-", "unicode-whitespace", f"sys_platform == 'linux' and{ws}python_version == '3.12'")
    add("-", "unicode-whitespace", f"({ws}sys_platform == 'linux')")
    add("-", "unicode-whitespace", f"(sys_platform == 'linux'{ws})")
    add("-", "unicode-whitespace", f"python_version == '3.12' or{ws}sys_platform == 'linux'")

# Escape decoding: supported, unknown, malformed and decode-once
# forms, in value and quoted-key positions.
ESCAPES = [
    r"lin\x75x",
    r"lin\\x75x",
    r"lin\165x",
    r"lin\u0075x",
    r"lin\U00000075x",
    r"lin\N{LATIN SMALL LETTER U}x",
    r"lin\N{latin small letter u}x",
    r"lin\qux",
    r"lin\nux",
    r"lin\tux",
    r"lin\aux",
    r"lin\bux",
    r"lin\fux",
    r"lin\rux",
    r"lin\vux",
    r"lin\0ux",
    r"lin\08ux",
    r"lin\xzzx",
    r"lin\x7x",
    r"\u75",
    r"\U00110000",
    r"\N{NO SUCH CHARACTER NAME}",
    r"\N{}",
    r"linux\\",
    "linux\\",
    r"sys_platfor\x6d",
    r"python_versio\x6e",
    r"\x65xtra",
    r"extr\x61",
    r"3.\x312",
    r"3\x2e12",
    r"bad\x3bvalue",
    r"bad\x29",
    r"\ud800",
    r"\udfff",
]
for escaped in ESCAPES:
    add("-", "escape", f"sys_platform == '{escaped}'")
    add("-", "escape", f"sys_platform != '{escaped}'")
    add("-", "escape", f"'{escaped}' == sys_platform")
    add("-", "escape", f"'linux' == '{escaped}'")
    add("-", "escape", f"python_version == '{escaped}'")
    add("-", "escape", f"python_version === '{escaped}'")
    add("-", "escape", f"extra == '{escaped}'")

# Boolean shapes over representative atoms: true, false, invalid,
# unevaluated (oracle-true and oracle-false) and extra.
ATOMS = {
    "true": "sys_platform == 'linux'",
    "false": "sys_platform == 'win32'",
    "invalid": "sys_platform === 'linux'",
    "uneval-true": "platform_release == '6.0.0'",
    "uneval-false": "platform_release == '9.9.9'",
    "extra-true": "extra == ''",
    "extra-false": "extra == 'test'",
    "version-true": "python_version == '3.12'",
    "version-false": "python_version == '3.13'",
    "unknown": "foo == 'bar'",
}
for left, right in product(ATOMS.values(), repeat=2):
    add("-", "boolean-pair", f"{left} and {right}")
    add("-", "boolean-pair", f"{left} or {right}")
    add("-", "boolean-pair-paren", f"({left}) and ({right})")
    add("-", "boolean-pair-paren", f"({left}) or ({right})")
for a, b, c in product(
    [ATOMS[k] for k in ["true", "false", "invalid", "uneval-true"]],
    repeat=3,
):
    add("-", "boolean-triple", f"{a} and {b} or {c}")
    add("-", "boolean-triple", f"{a} or {b} and {c}")
    add("-", "boolean-triple-paren", f"({a} or {b}) and {c}")
    add("-", "boolean-triple-paren", f"{a} and ({b} or {c})")
for atom in ATOMS.values():
    add("-", "boolean-not", f"not {atom}")
    add("-", "boolean-not", f"not ({atom})")
    add("-", "boolean-paren", f"(({atom}))")


def atom_values(lhs, op, rhs):
    """(oracle, expected), each True/False, or None when invalid."""
    if isinstance(lhs, Variable):
        key = lhs.value
        if key not in ENV:
            return None
        lhs_value = ENV[key]
        rhs_value = rhs.value
    else:
        lhs_value = lhs.value
        key = rhs.value
        if key not in ENV:
            return None
        rhs_value = ENV[key]
    lhs_value, rhs_value = _normalize(lhs_value, rhs_value, key=key)
    try:
        oracle = _eval_op(lhs_value, op, rhs_value, key=key)
    except UndefinedComparison:
        return None
    expected = False if key in UNEVALUATED else oracle
    return oracle, expected


def evaluate(node):
    """Evaluate a packaging marker list; None when any atom invalid."""
    groups = [[]]
    for item in node:
        if isinstance(item, list):
            value = evaluate(item)
            if value is None:
                return None
            groups[-1].append(value)
        elif isinstance(item, tuple):
            value = atom_values(*item)
            if value is None:
                return None
            groups[-1].append(value)
        elif item == "or":
            groups.append([])
        elif item == "and":
            pass
        else:  # pragma: no cover - parser invariant
            raise AssertionError(item)
    oracle = any(all(value[0] for value in group) for group in groups)
    expected = any(all(value[1] for value in group) for group in groups)
    return oracle, expected


def outcome(marker: str):
    try:
        parsed = _normalize_extra_values(parse_marker(marker))
    except Exception:
        return "invalid", "invalid"
    value = evaluate(parsed)
    if value is None:
        return "invalid", "invalid"
    return ("true" if value[0] else "false", "true" if value[1] else "false")


out = sys.stdout
out.write("# PEP 508 marker differential corpus\n")
out.write("# Oracle: packaging 26.3; environment: " + json.dumps(ENV, sort_keys=True) + "\n")
out.write("# Expected: packaging result, except a valid comparison whose semantic\n")
out.write("# key is implementation_version, platform_release, platform_version or\n")
out.write("# python_full_version is false (unevaluated-key divergence). Invalid\n")
out.write("# syntax and undefined comparisons are invalid in both columns.\n")
out.write("# Columns: label, class, oracle, expected, divergence, marker (JSON string)\n")
for label, klass, marker in rows:
    oracle, expected = outcome(marker)
    divergence = "unevaluated-key" if oracle != expected else "-"
    out.write(
        "\t".join(
            [label, klass, oracle, expected, divergence, json.dumps(marker, ensure_ascii=False)]
        )
        + "\n"
    )
print(f"# rows: {len(rows)}", file=sys.stderr)
