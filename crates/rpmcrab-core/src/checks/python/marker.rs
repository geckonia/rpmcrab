//! PEP 508 environment-marker parsing and evaluation.
//!
//! The parser follows the PEP 508 marker grammar as `packaging`
//! 26.3 implements it: a marker is a boolean combination (`and`
//! binds tighter than `or`, parentheses group) of comparisons
//! between two operands, each a bare environment variable or a
//! quoted string. Token boundaries come from the grammar: the
//! only whitespace is space and tab, keyword operators (`in`,
//! `not in`, `and`, `or`) need a word boundary after them but may
//! sit directly against a quote, and a quoted string runs to its
//! matching delimiter with Python string-literal escape decoding.
//!
//! Evaluation mirrors `packaging`: when the left operand is a
//! variable it names the environment key and the right operand
//! contributes its value (a variable there contributes its name);
//! when the left operand is a quoted string, the right operand's
//! value names the key. String keys use `packaging`'s operator
//! table (`<`/`>` always false, `<=`/`>=` string equality,
//! `in`/`not in` substring containment, `~=`/`===` undefined);
//! `python_version` comparisons build a PEP 440 specifier from
//! the operator and the non-environment operand, falling back to
//! the same table when that specifier is invalid. An invalid
//! comparison anywhere makes the whole marker invalid (`None`),
//! so boolean connectives cannot rescue it.
//!
//! Deliberate divergences from `packaging`:
//!
//! - Four environment keys are not evaluated
//!   (`implementation_version`, `platform_release`,
//!   `platform_version`, `python_full_version`): a valid
//!   comparison against one is false rather than a guess at the
//!   build host's value, while an invalid one stays invalid.
//! - `extras` and `dependency_groups` parse as variables but are
//!   absent from the metadata environment, so comparisons
//!   against them are invalid, matching `packaging` evaluating
//!   a requirement marker.
//! - A lone-surrogate escape (`'\ud800'`) decodes to U+FFFD,
//!   since a Rust `String` cannot hold it; it compares unequal
//!   to every pinned environment value, and an extra gated on
//!   it binds as U+FFFD in the leftover check.
//! - Parentheses nested deeper than 128 are invalid rather
//!   than recursing without bound on crafted metadata.
//! - The `python_version` environment value is parsed leniently
//!   (`_` separators, local segments) because it comes from RPM
//!   metadata, not Python metadata; quoted operands are held to
//!   strict PEP 440 validity.

use pep440_rs::Version as Pep440Version;

use super::{
    compare_versions, compare_versions_with_local, decode_marker_string, pep440_parse,
    pep440_parse_strict, pep440_parse_with_local, pep440_same_public, python_strip,
    rank_normalize_versions,
};

/// Strict PEP 440 validity for a metadata operand, with
/// arbitrary-precision numeric components (see
/// `rank_normalize_versions`).
fn strict_version(text: &str) -> Option<Pep440Version> {
    let (text, _) = rank_normalize_versions(text, "");
    pep440_parse_strict(&text)
}

/// Lenient parse for the environment value, with
/// arbitrary-precision numeric components.
fn lenient_version(text: &str) -> Option<Pep440Version> {
    let (text, _) = rank_normalize_versions(text, "");
    pep440_parse(&text)
}

fn lenient_version_with_local(text: &str) -> Option<Pep440Version> {
    let (text, _) = rank_normalize_versions(text, "");
    pep440_parse_with_local(&text)
}

/// Whether `prefix` is a valid prefix specifier for `==`/`!=`
/// `.*`: a plain release, strictly parsed, with no local
/// segment and no whitespace anywhere.
fn prefix_is_valid(prefix: &str) -> bool {
    if prefix.contains('+')
        || prefix
            .chars()
            .any(|c| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c))
    {
        return false;
    }
    match strict_version(prefix) {
        Some(v) => v.pre().is_none() && v.post().is_none() && v.dev().is_none(),
        None => false,
    }
}

/// Whether the marker parses at all (validity only, no
/// evaluation): packaging rejects a requirement whose marker
/// does not parse.
pub(super) fn is_valid(marker: &str) -> bool {
    Parser::new(marker).parse().is_some()
}

/// Evaluate a marker in the pinned environment, with `extra`
/// bound to the requested extra (`""` when none is requested).
/// `None` when the marker is invalid.
pub(super) fn evaluate(marker: &str, python_version: &str, extra: &str) -> Option<bool> {
    let expr = Parser::new(marker).parse()?;
    evaluate_expr(&expr, python_version, extra)
}

/// The extra names a marker gates on: the quoted side of an
/// `extra == "<name>"` comparison in either operand order
/// (including the quoted-key form `'name' == 'extra'`), skipping
/// the empty name. An invalid marker names no extras.
pub(super) fn extra_names(marker: &str) -> Vec<String> {
    let mut names = Vec::new();
    if let Some(expr) = Parser::new(marker).parse() {
        collect_extra_names(&expr, &mut names);
    }
    names
}

fn collect_extra_names(expr: &Expr, names: &mut Vec<String>) {
    match expr {
        Expr::And(items) | Expr::Or(items) => {
            for item in items {
                collect_extra_names(item, names);
            }
        }
        Expr::Comparison(cmp) => {
            if cmp.op != Op::Eq {
                return;
            }
            let name = match (&cmp.lhs, &cmp.rhs) {
                (Operand::Variable(key), Operand::Value(value)) if key == "extra" => Some(value),
                (Operand::Value(value), Operand::Variable(key)) if key == "extra" => Some(value),
                (Operand::Value(value), Operand::Value(key)) if key == "extra" => Some(value),
                _ => None,
            };
            if let Some(name) = name
                && !name.is_empty()
                && !names.contains(name)
            {
                names.push(name.clone());
            }
        }
    }
}

#[derive(Debug)]
enum Expr {
    Comparison(Comparison),
    And(Vec<Expr>),
    Or(Vec<Expr>),
}

#[derive(Debug)]
struct Comparison {
    lhs: Operand,
    op: Op,
    rhs: Operand,
}

#[derive(Debug)]
enum Operand {
    /// A bare environment variable, canonicalised (legacy
    /// spellings such as `sys.platform` map to `sys_platform`).
    Variable(String),
    /// A quoted string, escapes decoded.
    Value(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Op {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Compatible,
    Arbitrary,
    In,
    NotIn,
}

/// The bare-variable spellings the grammar accepts, longest
/// first so `platform.python_implementation` wins over its
/// prefixes and `extras` over `extra`, each with the canonical
/// name evaluation sees.
const VARIABLES: &[(&str, &str)] = &[
    (
        "platform.python_implementation",
        "platform_python_implementation",
    ),
    (
        "platform_python_implementation",
        "platform_python_implementation",
    ),
    ("implementation_version", "implementation_version"),
    ("platform_release", "platform_release"),
    ("python_full_version", "python_full_version"),
    ("platform_version", "platform_version"),
    ("platform.version", "platform_version"),
    ("platform.machine", "platform_machine"),
    ("platform_machine", "platform_machine"),
    ("implementation_name", "implementation_name"),
    ("platform_system", "platform_system"),
    ("python_implementation", "platform_python_implementation"),
    ("dependency_groups", "dependency_groups"),
    ("python_version", "python_version"),
    ("sys.platform", "sys_platform"),
    ("sys_platform", "sys_platform"),
    ("os.name", "os_name"),
    ("os_name", "os_name"),
    ("extras", "extras"),
    ("extra", "extra"),
];

/// Parentheses nested deeper than this are invalid rather than
/// recursing without bound on crafted metadata.
const MAX_DEPTH: usize = 128;

struct Parser<'a> {
    input: &'a str,
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(input: &'a str) -> Self {
        Self { input, pos: 0 }
    }

    fn parse(mut self) -> Option<Expr> {
        let expr = self.parse_or(0)?;
        self.skip_ws();
        if self.pos == self.input.len() {
            Some(expr)
        } else {
            None
        }
    }

    fn rest(&self) -> &'a str {
        &self.input[self.pos..]
    }

    /// The grammar's whitespace token is space and tab only; any
    /// other whitespace character is a syntax error where it
    /// stands.
    fn skip_ws(&mut self) {
        while matches!(self.rest().chars().next(), Some(' ' | '\t')) {
            self.pos += 1;
        }
    }

    fn parse_or(&mut self, depth: usize) -> Option<Expr> {
        let mut items = vec![self.parse_and(depth)?];
        while self.consume_keyword("or") {
            items.push(self.parse_and(depth)?);
        }
        Some(if items.len() == 1 {
            items.pop().unwrap()
        } else {
            Expr::Or(items)
        })
    }

    fn parse_and(&mut self, depth: usize) -> Option<Expr> {
        let mut items = vec![self.parse_atom(depth)?];
        while self.consume_keyword("and") {
            items.push(self.parse_atom(depth)?);
        }
        Some(if items.len() == 1 {
            items.pop().unwrap()
        } else {
            Expr::And(items)
        })
    }

    fn parse_atom(&mut self, depth: usize) -> Option<Expr> {
        self.skip_ws();
        if self.rest().starts_with('(') {
            if depth >= MAX_DEPTH {
                return None;
            }
            self.pos += 1;
            let inner = self.parse_or(depth + 1)?;
            self.skip_ws();
            if !self.rest().starts_with(')') {
                return None;
            }
            self.pos += 1;
            return Some(inner);
        }
        let lhs = self.parse_operand()?;
        let op = self.parse_operator()?;
        let rhs = self.parse_operand()?;
        Some(Expr::Comparison(Comparison { lhs, op, rhs }))
    }

    fn parse_operand(&mut self) -> Option<Operand> {
        self.skip_ws();
        let rest = self.rest();
        if let Some(quote) = rest.chars().next().filter(|c| *c == '"' || *c == '\'') {
            return self.parse_quoted(quote).map(Operand::Value);
        }
        for (spelling, canonical) in VARIABLES {
            if let Some(after) = rest.strip_prefix(spelling)
                && !after
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                self.pos += spelling.len();
                return Some(Operand::Variable((*canonical).to_string()));
            }
        }
        None
    }

    /// A quoted string runs to its matching delimiter; a
    /// backslash does not escape the delimiter for tokenisation
    /// (`'lin\'ux'` is the string `'lin\'` followed by junk).
    /// A literal newline or carriage return inside the string is
    /// invalid unless a single backslash continues the line, a
    /// literal NUL is invalid, and the contents decode with
    /// Python escape semantics.
    fn parse_quoted(&mut self, quote: char) -> Option<String> {
        let rest = self.rest();
        let inner = &rest[quote.len_utf8()..];
        let mut backslashes = 0usize;
        let mut cr_continuation = false;
        for (i, c) in inner.char_indices() {
            // The LF of a backslash-CRLF line continuation is
            // part of the continuation, not a bare newline.
            if c == '\n' && cr_continuation {
                cr_continuation = false;
                backslashes = 0;
                continue;
            }
            cr_continuation = false;
            match c {
                c if c == quote => {
                    let raw = &inner[..i];
                    self.pos += quote.len_utf8() + i + quote.len_utf8();
                    return decode_marker_string(raw).map(|v| v.into_owned());
                }
                '\0' => return None,
                '\\' => backslashes += 1,
                '\n' | '\r' => {
                    if backslashes.is_multiple_of(2) {
                        return None;
                    }
                    cr_continuation = c == '\r';
                    backslashes = 0;
                }
                _ => backslashes = 0,
            }
        }
        None
    }

    fn parse_operator(&mut self) -> Option<Op> {
        self.skip_ws();
        if self.consume_keyword("not") {
            // `not` and `in` are separate tokens: whitespace is
            // required between them.
            let before = self.pos;
            self.skip_ws();
            if self.pos == before || !self.consume_keyword("in") {
                return None;
            }
            return Some(Op::NotIn);
        }
        if self.consume_keyword("in") {
            return Some(Op::In);
        }
        for (spelling, op) in [
            ("===", Op::Arbitrary),
            ("==", Op::Eq),
            ("!=", Op::Ne),
            ("~=", Op::Compatible),
            ("<=", Op::Le),
            (">=", Op::Ge),
            ("<", Op::Lt),
            (">", Op::Gt),
        ] {
            if self.rest().starts_with(spelling) {
                self.pos += spelling.len();
                return Some(op);
            }
        }
        None
    }

    /// Consume a keyword token at the current position (after
    /// optional whitespace): the spelling must be followed by a
    /// word boundary, so `andrew` and `inside` are not keywords
    /// while `in'linux'` and `'linux'and` are.
    fn consume_keyword(&mut self, keyword: &str) -> bool {
        self.skip_ws();
        let Some(after) = self.rest().strip_prefix(keyword) else {
            return false;
        };
        if after
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return false;
        }
        self.pos += keyword.len();
        true
    }
}

fn evaluate_expr(expr: &Expr, python_version: &str, extra: &str) -> Option<bool> {
    match expr {
        Expr::Comparison(cmp) => evaluate_comparison(cmp, python_version, extra),
        // Every branch is evaluated: an invalid comparison
        // anywhere invalidates the whole marker, even beside a
        // branch that already decides the outcome.
        Expr::And(items) => {
            let mut holds = true;
            for item in items {
                holds &= evaluate_expr(item, python_version, extra)?;
            }
            Some(holds)
        }
        Expr::Or(items) => {
            let mut holds = false;
            for item in items {
                holds |= evaluate_expr(item, python_version, extra)?;
            }
            Some(holds)
        }
    }
}

/// The pinned environment: the port runs on Linux with CPython,
/// mirroring the reference environment. `None` is a known key
/// whose value is not evaluated; the outer `None` is a key
/// absent from the environment, which is invalid.
fn environment_value(key: &str, python_version: &str, extra: &str) -> Option<Option<String>> {
    Some(Some(match key {
        "extra" => canonicalize_extra(extra),
        "implementation_name" => "cpython".to_string(),
        "os_name" => "posix".to_string(),
        "platform_machine" => "x86_64".to_string(),
        "platform_python_implementation" => "CPython".to_string(),
        "platform_system" => "Linux".to_string(),
        "python_version" => python_version.to_string(),
        "sys_platform" => "linux".to_string(),
        "implementation_version"
        | "platform_release"
        | "platform_version"
        | "python_full_version" => return Some(None),
        _ => return None,
    }))
}

/// Extra names compare canonicalised: runs of `-`, `_` and `.`
/// collapse to `-`, lowercased. The empty name stays empty.
fn canonicalize_extra(name: &str) -> String {
    if name.is_empty() {
        return String::new();
    }
    // Lowercase the whole string first, then collapse
    // separators: lowercasing is context-sensitive (Greek
    // final sigma, and `.` is case-ignorable where `-`/`_`
    // are not), so the order is observable.
    let lowered = name.to_lowercase();
    let mut out = String::with_capacity(lowered.len());
    let mut separator = false;
    for c in lowered.chars() {
        if matches!(c, '-' | '_' | '.') {
            if !separator {
                out.push('-');
            }
            separator = true;
        } else {
            separator = false;
            out.push(c);
        }
    }
    out
}

/// Whether `op` is defined for `key` at all: `~=` and `===`
/// build a PEP 440 specifier, so they exist only on the version
/// keys; on a string key they are undefined in either direction.
fn version_operator_is_defined(key: &str, op: Op) -> bool {
    !matches!(op, Op::Compatible | Op::Arbitrary)
        || matches!(
            key,
            "implementation_version"
                | "platform_release"
                | "python_full_version"
                | "python_version"
        )
}

fn evaluate_comparison(cmp: &Comparison, python_version: &str, extra: &str) -> Option<bool> {
    // Resolve the semantic key and the two compared values the
    // way `packaging` does: a variable on the left names the key
    // and resolves to its environment value, the right operand
    // contributing its value or, for a variable, its name; a
    // quoted string on the left is the candidate and the right
    // operand's value names the key.
    let (key, lhs_value, rhs_value, lhs_is_variable) = match (&cmp.lhs, &cmp.rhs) {
        (Operand::Variable(key), rhs) => {
            let rhs_value = match rhs {
                Operand::Variable(name) => name.clone(),
                Operand::Value(value) => value.clone(),
            };
            (key.clone(), None, rhs_value, true)
        }
        (Operand::Value(value), rhs) => {
            let key = match rhs {
                Operand::Variable(name) => name.clone(),
                Operand::Value(value) => value.clone(),
            };
            (key, Some(value.clone()), String::new(), false)
        }
    };
    let env_value = environment_value(&key, python_version, extra)?;
    let Some(env_value) = env_value else {
        // An unevaluated key fails closed, but only for a valid
        // comparison: `~=`/`===` on a string key, and a forward
        // `~=`/`===` whose operand is not a valid specifier, are
        // undefined rather than false. In the reversed form the
        // specifier is built from the unknown environment value,
        // so there is no operand to validate.
        if !version_operator_is_defined(&key, cmp.op) {
            return None;
        }
        if lhs_is_variable {
            match cmp.op {
                Op::Compatible if !compatible_release_operand_is_valid(&rhs_value) => {
                    return None;
                }
                Op::Arbitrary if !arbitrary_equality_operand_is_valid(&rhs_value) => {
                    return None;
                }
                _ => {}
            }
        }
        return Some(false);
    };
    let (lhs_value, rhs_value) = if lhs_is_variable {
        (env_value, rhs_value)
    } else {
        (lhs_value.unwrap(), env_value)
    };
    // Extra comparisons canonicalise a quoted literal compared
    // against the `extra` variable (the environment side is
    // canonicalised in `environment_value`); a quoted-key form
    // (`'name' == 'extra'`) and a variable name on the other
    // side are not canonicalised, matching `packaging`.
    let canonicalise_literal = key == "extra"
        && matches!(
            (&cmp.lhs, &cmp.rhs),
            (Operand::Variable(k), Operand::Value(_))
                | (Operand::Value(_), Operand::Variable(k))
                if k == "extra"
        );
    let (lhs_value, rhs_value) = if canonicalise_literal {
        if lhs_is_variable {
            (lhs_value, canonicalize_extra(&rhs_value))
        } else {
            (canonicalize_extra(&lhs_value), rhs_value)
        }
    } else {
        (lhs_value, rhs_value)
    };
    if key == "python_version" {
        return match cmp.op {
            Op::In => Some(rhs_value.contains(&lhs_value)),
            Op::NotIn => Some(!rhs_value.contains(&lhs_value)),
            _ if lhs_is_variable => python_version_forward(cmp.op, &lhs_value, &rhs_value),
            _ => python_version_reversed(cmp.op, &lhs_value, &rhs_value),
        };
    }
    string_comparison(cmp.op, &lhs_value, &rhs_value)
}

/// `packaging`'s operator table for string keys, and the
/// fallback for a `python_version` comparison whose specifier
/// is invalid: `<`/`>` are always false, `<=`/`>=` are string
/// equality, `in`/`not in` are substring containment, and
/// `~=`/`===` are undefined.
fn string_comparison(op: Op, lhs: &str, rhs: &str) -> Option<bool> {
    Some(match op {
        Op::Eq | Op::Le | Op::Ge => lhs == rhs,
        Op::Ne => lhs != rhs,
        Op::Lt | Op::Gt => false,
        Op::In => rhs.contains(lhs),
        Op::NotIn => !rhs.contains(lhs),
        Op::Compatible | Op::Arbitrary => return None,
    })
}

/// `python_version <op> '<operand>'`: the environment value is
/// the candidate and the quoted operand builds the specifier.
/// An operand that is not a valid specifier for the operator
/// falls back to the string operator table; only `~=` and an
/// invalid `===` operand are undefined there.
fn python_version_forward(op: Op, env: &str, want: &str) -> Option<bool> {
    if op == Op::Compatible {
        return compatible_release_holds(env, want);
    }
    if op == Op::Arbitrary {
        // The specifier strips surrounding whitespace, but
        // whitespace inside the operand, `;` or `)` make it
        // invalid, and the comparison undefined.
        if !arbitrary_equality_operand_is_valid(want) {
            return None;
        }
        return Some(env == python_strip(want));
    }
    // Trim specifier whitespace before recognising wildcards;
    // the original operand is kept for the string fallback.
    if let Some(prefix) = python_strip(want).strip_suffix(".*") {
        if !matches!(op, Op::Eq | Op::Ne) {
            // An ordering operator with a `.*` operand is not a
            // valid specifier: the string table applies.
            return string_comparison(op, env, want);
        }
        // An unparsable candidate is a definite false, but only
        // for a valid prefix specifier; an invalid prefix falls
        // back to the string operators.
        if prefix_is_valid(prefix) && lenient_version_with_local(env).is_none() {
            return Some(false);
        }
        if prefix_is_valid(prefix)
            && let Some(holds) = version_prefix_holds(env, prefix)
        {
            return Some(if op == Op::Eq { holds } else { !holds });
        }
        return Some(if op == Op::Eq {
            env == want
        } else {
            env != want
        });
    }
    // The operand is Python metadata: strict PEP 440 validity.
    // A local segment, an `_` separator or a non-version is not
    // a valid specifier for the ordering operators, so the
    // string table applies; `==`/`!=` with a local operand are
    // valid specifiers and compare with the local segment kept.
    if strict_version(want).is_none() {
        return string_comparison(op, env, want);
    }
    // PEP 440 exclusion: `<V` excludes pre-releases of V itself
    // and `>V` excludes post-releases of V itself, for a plain
    // release bound V. The environment value is not always a
    // plain release, so the candidate side needs the guard too.
    if matches!(op, Op::Lt | Op::Gt)
        && let (env_t, want_t) = rank_normalize_versions(env, want)
        && let (Some(env_v), Some(want_v)) = (pep440_parse(&env_t), pep440_parse(&want_t))
        && pep440_same_public(&env_v, &want_v)
        && want_v.pre().is_none()
        && want_v.post().is_none()
        && want_v.dev().is_none()
        && ((op == Op::Lt && (env_v.pre().is_some() || env_v.dev().is_some()))
            || (op == Op::Gt && env_v.post().is_some()))
    {
        return Some(false);
    }
    // An unparsable candidate with a parseable operand is a
    // definite false for every operator, `!=` included: the
    // specifier does not contain it.
    if lenient_version_with_local(env).is_none() {
        return Some(false);
    }
    let cmp = match compare_versions(env, want) {
        Some(cmp) if !want.contains('+') => cmp,
        _ => {
            if matches!(op, Op::Eq | Op::Ne)
                && want.contains('+')
                && let Some(cmp) = compare_versions_with_local(env, want)
            {
                return Some(if op == Op::Eq { cmp == 0 } else { cmp != 0 });
            }
            return string_comparison(op, env, want);
        }
    };
    Some(match op {
        Op::Eq => cmp == 0,
        Op::Ne => cmp != 0,
        Op::Lt => cmp < 0,
        Op::Le => cmp <= 0,
        Op::Gt => cmp > 0,
        Op::Ge => cmp >= 0,
        _ => unreachable!("handled above"),
    })
}

/// `'<candidate>' <op> python_version`: the quoted value is the
/// candidate and the environment value builds the specifier, so
/// specifier validity is decided from the environment value
/// first and an invalid specifier falls back to the string
/// operator table (`~=` undefined).
fn python_version_reversed(op: Op, want: &str, env: &str) -> Option<bool> {
    if op != Op::Arbitrary && lenient_version(env).is_none() {
        if op == Op::Compatible {
            return None;
        }
        return string_comparison(op, want, env);
    }
    // A local segment in the environment value makes the
    // specifier invalid for `~=` and the ordering operators,
    // and for `==`/`!=` unless it parses fully with the local
    // segment kept.
    if env.contains('+') && op != Op::Arbitrary {
        if op == Op::Compatible {
            return None;
        }
        if matches!(op, Op::Eq | Op::Ne) {
            if lenient_version_with_local(env).is_none() {
                return Some(if op == Op::Eq {
                    env == want
                } else {
                    env != want
                });
            }
        } else {
            return string_comparison(op, want, env);
        }
    }
    // `~=` needs a specifier with at least two release
    // segments; a single-segment environment value makes the
    // comparison undefined, whatever the candidate is.
    if op == Op::Compatible {
        let ok = matches!(lenient_version(env), Some(v) if v.release().len() >= 2);
        if !ok {
            return None;
        }
    }
    // An unparsable candidate is a definite false for a valid
    // specifier, `!=` included. The candidate is metadata, so
    // validity is strict.
    if op != Op::Arbitrary && strict_version(want).is_none() {
        return Some(false);
    }
    if env.contains('+') && matches!(op, Op::Eq | Op::Ne) {
        let cmp = compare_versions_with_local(env, want)?;
        return Some(if op == Op::Eq { cmp == 0 } else { cmp != 0 });
    }
    if op == Op::Compatible {
        return reversed_compatible_release_holds(env, want);
    }
    if op == Op::Arbitrary {
        // Reversed arbitrary equality compares the candidate
        // raw: packaging 26.3 does not strip it (the corpus
        // pins `' 3.12' === python_version` false), unlike the
        // forward specifier operand.
        return Some(want == env);
    }
    // PEP 440 exclusion, mirrored: the bound is the environment
    // value and must itself be a plain release.
    if matches!(op, Op::Lt | Op::Gt)
        && let (want_t, env_t) = rank_normalize_versions(want, env)
        && let (Some(want_v), Some(env_v)) = (pep440_parse(&want_t), pep440_parse(&env_t))
        && pep440_same_public(&want_v, &env_v)
        && env_v.pre().is_none()
        && env_v.post().is_none()
        && env_v.dev().is_none()
        && ((op == Op::Lt && (want_v.pre().is_some() || want_v.dev().is_some()))
            || (op == Op::Gt && want_v.post().is_some()))
    {
        return Some(false);
    }
    let cmp = compare_versions(env, want)?;
    Some(match op {
        Op::Eq => cmp == 0,
        Op::Ne => cmp != 0,
        Op::Lt => cmp > 0,
        Op::Le => cmp >= 0,
        Op::Gt => cmp < 0,
        Op::Ge => cmp <= 0,
        _ => unreachable!("handled above"),
    })
}

/// Whether `version`'s release starts with `prefix`'s release
/// (zero-padded): the prefix match behind `== '3.*'`. `None`
/// when either side is not a PEP 440 version or the prefix is
/// not a plain release.
fn version_prefix_holds(version: &str, prefix: &str) -> Option<bool> {
    if prefix.contains('+') {
        return None;
    }
    let (version_t, prefix_t) = rank_normalize_versions(version, prefix);
    let current = pep440_parse(&version_t)?;
    let want = pep440_parse(&prefix_t)?;
    if current.epoch() != want.epoch() {
        return Some(false);
    }
    if want.pre().is_some() || want.post().is_some() || want.dev().is_some() {
        return None;
    }
    let (cur, pre) = (current.release(), want.release());
    Some((0..pre.len()).all(|i| cur.get(i).copied().unwrap_or(0) == pre[i]))
}

/// Whether `operand` is a valid compatible-release (`~=`)
/// specifier: a strict PEP 440 version with at least two
/// release segments and no local segment.
fn compatible_release_operand_is_valid(operand: &str) -> bool {
    if operand.contains('+') {
        return false;
    }
    let Some(want) = strict_version(operand) else {
        return false;
    };
    want.release().len() >= 2
}

/// Whether `operand` is a valid arbitrary-equality (`===`)
/// operand: everything except whitespace, `;` and `)`, after
/// trimming surrounding whitespace.
fn arbitrary_equality_operand_is_valid(operand: &str) -> bool {
    !python_strip(operand)
        .chars()
        .any(|c| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c) || c == ';' || c == ')')
}

/// Whether `version` satisfies `~= operand`: `>= operand` and
/// a prefix match on the operand with its last release segment
/// dropped. `None` when the operand is not a valid specifier.
fn compatible_release_holds(version: &str, operand: &str) -> Option<bool> {
    if !compatible_release_operand_is_valid(operand) {
        return None;
    }
    let (version_t, operand_t) = rank_normalize_versions(version, operand);
    let want = pep440_parse_strict(&operand_t)?;
    // An unparsable candidate never satisfies a valid
    // specifier: a definite false, not invalidity.
    let current = match pep440_parse_with_local(&version_t) {
        Some(v) => v,
        None => return Some(false),
    };
    if current.epoch() != want.epoch() {
        return Some(false);
    }
    let release = want.release();
    if compare_versions(version, operand)? < 0 {
        return Some(false);
    }
    let prefix = &release[..release.len() - 1];
    Some((0..prefix.len()).all(|i| current.release().get(i).copied().unwrap_or(0) == prefix[i]))
}

/// Whether the quoted `want` satisfies `~= <env>`: the specifier
/// is built from the environment value. A local segment on the
/// candidate is compared away.
fn reversed_compatible_release_holds(env: &str, want: &str) -> Option<bool> {
    let (env_t, want_t) = rank_normalize_versions(env, want);
    let env_version = pep440_parse(&env_t)?;
    let release = env_version.release();
    if release.len() < 2 {
        return None;
    }
    let want_version = pep440_parse_strict(&want_t)?;
    if want_version.epoch() != env_version.epoch() {
        return Some(false);
    }
    if compare_versions(want, env)? < 0 {
        return Some(false);
    }
    let prefix = &release[..release.len() - 1];
    Some(
        (0..prefix.len()).all(|i| want_version.release().get(i).copied().unwrap_or(0) == prefix[i]),
    )
}
