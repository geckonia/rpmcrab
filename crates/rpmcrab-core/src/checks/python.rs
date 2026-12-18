//! `PythonCheck` — Python packaging checks.
//!
//! Ported from `rpmlint/checks/PythonCheck.py`. Findings:
//! `python-doc-in-package`, `python-sphinx-doctrees-leftover`,
//! `python-egg-info-distutils-style`, `python-tests-in-site-packages`,
//! `python-doc-in-site-packages`, `python-src-in-site-packages`,
//! `python-pyc-multiple-versions`, `python-missing-require`,
//! `python-leftover-require`.
//!
//! The require/metadata coherence tags — `python-unflavoured-require`,
//! `python-dist-info-version-mismatch`,
//! `python-require-floor-below-metadata`,
//! `python-require-unversioned-despite-metadata-floor` and
//! `python-require-upper-bound-contradicts-metadata` (#1232), plus the
//! `python-missing-require` satisfaction changes they ride on — are
//! crab-only (#1024, ledgered in
//! `data/divergences/PythonCheck.toml`): the package's own
//! `python3.Xdist()` Provides satisfy its declared requirements, a
//! requirement met only by a bare `python-<name>` Require is reported
//! under its own tag, the shipped dist-info version is compared against
//! the RPM version under PEP 440, and an RPM Require that carries
//! no version, or whose floor sits below the floor the shipped
//! metadata declares, is reported under its own tag.
//!
//! Requirement metadata is read from `egg-info/requires.txt` or
//! `dist-info/METADATA` natively (no `importlib.metadata`); environment
//! markers are evaluated for the common `python_version` / `sys_platform`
//! cases.
//!
//! `python-leftover-require` is computed once per package over the
//! union of all its dist-infos and resolved after the whole run has
//! been checked: a leftover is suppressed when the package's shipped
//! code provably imports the dependency — an exact dotted module
//! path, with string literals, comments and `/usr/share/doc`
//! examples not counting as code — and a package shipping no
//! Python code never produces one (#481). A requirement the package's
//! own metadata declares under a named extra also counts as declared
//! once that extra is requested, so an RPM Require for it is not a
//! leftover even though the marker does not hold with no extra
//! requested (deliberate divergence from the reference, ledgered in
//! `data/divergences/PythonCheck.toml`).

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::path::Path;

use fancy_regex::Regex;
use librpm::Tag;
use pep440_rs::Version as Pep440Version;
use std::sync::OnceLock;

use crate::check::{Check, add_info, make_finding};
use crate::checks::is_match;
use crate::config::Config;
use crate::filter::Filter;
use crate::level::Level;
use crate::pkg::Pkg;

mod marker;

/// Evaluate one PEP 508 environment marker in the pinned
/// environment (`extra` bound to the requested extra, `""` when
/// none is requested); `None` when the marker is invalid. `pub`
/// (rather than private) solely so the external benchmark
/// `benches/hot_paths.rs` can call the production evaluator.
#[doc(hidden)]
pub fn evaluate_marker(marker: &str, python_version: &str, extra: &str) -> Option<bool> {
    marker::evaluate(marker, python_version, extra)
}

pub struct PythonCheck {
    pyc_version: Option<String>,
    checked_files: usize,
    default_python: String,
    /// Distro stem equivalences from the `PythonModuleStems` config
    /// table (canonical module name -> acceptable stems): SUSE naming
    /// policy, applied as additional name variants when testing
    /// declared requirements. Absent config means an empty map and
    /// behaviour byte-identical to today.
    module_stems: HashMap<String, Vec<String>>,
    /// Deferred `python-leftover-require` candidates, resolved in
    /// `after_checks` once every package in the run has contributed its
    /// provider metadata (#481).
    leftover_packages: Vec<LeftoverPackage>,
    /// `(module path, provider key)` pairs seen so far: which provider
    /// (by normalised distribution name or by the providing package's
    /// name) ships which exact dotted module path, from dist-info
    /// metadata and from site-packages file lists.
    provider_modules: Vec<(String, String)>,
}

/// One package's deferred leftover candidates (#481).
struct LeftoverPackage {
    name: String,
    arch: String,
    /// Dotted module paths imported by the package's shipped Python
    /// code (`azure.mgmt.network`, not just `azure`).
    imports: HashSet<String>,
    /// RPM require strings no dist-info of the package accounts for,
    /// deduplicated, in first-seen order.
    candidates: Vec<String>,
}

/// Cross-package leftover state, exported per package and merged before
/// `after_checks` (`rpmlint#1595`).
struct PythonLeftoverState {
    packages: Vec<LeftoverPackage>,
    provider_modules: Vec<(String, String)>,
}

/// One parsed dist-info / egg-info of a package.
struct DistInfo {
    reqs: Vec<Requirement>,
    python_version: String,
    /// Directory holding the `METADATA` / `requires.txt`, for the
    /// sibling `top_level.txt` / `RECORD`.
    dir: String,
    /// The distribution's own name (`Name:` for dist-info, derived from
    /// the directory name for egg-info).
    dist_name: Option<String>,
    /// The dist-info `Version:` header (dist-info only; egg-info
    /// carries no version this port reads).
    metadata_version: Option<String>,
}

/// A parsed requirement: distribution name, environment marker, extras,
/// and the raw version specifier (possibly empty).
struct Requirement {
    name: String,
    marker: Option<String>,
    extras: Vec<String>,
    specifier: String,
}

impl PythonCheck {
    /// Fallback `python_version` marker value when `PythonDefaultVersion`
    /// is empty (as in the shipped defaults). The reference evaluates
    /// markers with the interpreter running rpmlint
    /// (`platform.python_version_tuple()[:2]`, `PythonCheck.py:140`) and
    /// never reads this key; the port consults it deliberately so a distro
    /// can pin the marker-evaluation version via config without rebuilding
    /// (ledgered under `PythonCheck` in `tests/parity/divergences.toml`).
    const DEFAULT_PYTHON: &'static str = "3.12";

    pub fn new(config: &Config) -> Self {
        let default_python = config
            .configuration
            .get("PythonDefaultVersion")
            .and_then(toml::Value::as_str)
            .filter(|v| !v.is_empty())
            .unwrap_or(Self::DEFAULT_PYTHON)
            .to_string();
        Self {
            pyc_version: None,
            checked_files: 0,
            default_python,
            module_stems: Self::parse_module_stems(config),
            leftover_packages: Vec::new(),
            provider_modules: Vec::new(),
        }
    }

    /// Canonical lookup key for a `PythonModuleStems` module name:
    /// PEP 503 form, matching the matcher's own normalisation, so the
    /// `PyGObject`/`pygobject` spelling pair -- and dotted or
    /// multi-separator rows -- need a single table entry.
    fn stem_key(name: &str) -> String {
        pep503(name)
    }

    /// Read the `PythonModuleStems` array-of-tables from the merged
    /// configuration into canonical-key -> stems. Malformed entries
    /// are skipped, never fatal: a bad table must not break the check.
    fn parse_module_stems(config: &Config) -> HashMap<String, Vec<String>> {
        let mut out = HashMap::new();
        let Some(toml::Value::Array(entries)) = config.configuration.get("PythonModuleStems")
        else {
            return out;
        };
        for entry in entries {
            let Some(table) = entry.as_table() else {
                continue;
            };
            let Some(module) = table.get("module").and_then(toml::Value::as_str) else {
                continue;
            };
            let Some(toml::Value::Array(stems)) = table.get("stems") else {
                continue;
            };
            let stems: Vec<String> = stems
                .iter()
                .filter_map(toml::Value::as_str)
                .filter(|s| !s.is_empty())
                .map(str::to_string)
                .collect();
            if stems.is_empty() {
                continue;
            }
            // Duplicate keys merge: a later row extends the earlier
            // list instead of silently dropping it.
            out.entry(Self::stem_key(module)).or_default().extend(stems);
        }
        out
    }

    /// Additional name variants for a declared requirement from a
    /// stem table, without a check instance (for the leftover
    /// matcher, which is a free function).
    fn stem_variants_for(
        stems: &HashMap<String, Vec<String>>,
        name: &str,
        extras: &[String],
    ) -> Vec<String> {
        let Some(list) = stems.get(&Self::stem_key(name)) else {
            return Vec::new();
        };
        list.iter()
            .flat_map(|stem| Self::module_names(stem, extras))
            .collect()
    }

    /// Additional name variants for a declared requirement from the
    /// distro stem table: each stem goes through the same
    /// `module_names` expansion (including extras) as the declared
    /// name itself, so a stem satisfies through exactly the same
    /// anchored forms.
    fn stem_variants(&self, name: &str, extras: &[String]) -> Vec<String> {
        Self::stem_variants_for(&self.module_stems, name, extras)
    }

    fn sitelib_pattern() -> &'static str {
        r"/usr/lib[^/]*/python([^/]*)/site-packages"
    }

    /// `(regex, key)` for warning paths.
    fn warn_paths() -> &'static [(Regex, &'static str)] {
        static WARN_PATHS: OnceLock<Vec<(Regex, &'static str)>> = OnceLock::new();
        WARN_PATHS.get_or_init(|| {
            vec![
                (
                    Regex::new(&format!("{}/[^/]+/docs?$", Self::sitelib_pattern()))
                        .expect("static"),
                    "doc",
                ),
                (Regex::new(r".*/\.doctrees$").expect("static"), "sphinx"),
            ]
        })
    }

    /// `(regex, key)` for error paths.
    fn err_paths() -> &'static [(Regex, &'static str)] {
        static ERR_PATHS: OnceLock<Vec<(Regex, &'static str)>> = OnceLock::new();
        ERR_PATHS.get_or_init(|| {
            vec![
                (
                    Regex::new(&format!("{}/tests?$", Self::sitelib_pattern())).expect("static"),
                    "tests",
                ),
                (
                    Regex::new(&format!("{}/docs?$", Self::sitelib_pattern())).expect("static"),
                    "doc",
                ),
                (
                    Regex::new(&format!("{}/src$", Self::sitelib_pattern())).expect("static"),
                    "src",
                ),
            ]
        })
    }

    /// Name variants: the name itself plus `-`/`_` swaps, plus
    /// `name-extra` variants for each extra (reference `_module_names`).
    fn module_names(name: &str, extras: &[String]) -> Vec<String> {
        let mut out = vec![
            name.to_string(),
            name.replace('-', "_"),
            name.replace('_', "-"),
        ];
        for extra in extras {
            out.extend(Self::module_names(&format!("{name}-{extra}"), &[]));
        }
        out
    }

    /// One parsed requirement: name, environment marker, extras.
    fn parse_requirements(
        content: &str,
        is_metadata: bool,
        _python_version: &str,
    ) -> Vec<Requirement> {
        if is_metadata {
            // The Requires-Dist fields of the header block, read
            // through the shared header helper: field names match
            // case-insensitively, the block ends at the first blank
            // line, and folded continuation lines are not headers.
            return Self::metadata_headers(content, "Requires-Dist")
                .iter()
                .filter_map(|req| Self::split_marker_opt(req))
                .collect();
        }
        let mut out = Vec::new();
        let mut section: Option<String> = None;
        for line in Self::python_splitlines(content) {
            // `importlib.metadata` strips the whole requires.txt
            // line (Sectioned.read maps str.strip over
            // str.splitlines) before parsing, so Python
            // whitespace at the line edges never reaches the
            // requirement or its marker. Inside the marker the
            // stricter space/tab rule still applies, as it does
            // for Requires-Dist.
            let detected = Self::python_strip(line);
            let line = detected;
            // requires.txt: sections like `[section]`, `[section:marker]`,
            // or `[:marker]`. The reference (`importlib.metadata`) synthesizes
            // `extra == "<section>"` markers for named sections.
            if detected.starts_with('[') && detected.ends_with(']') {
                // importlib Sectioned.read strips every bracket
                // character from both ends (`value.strip('[]')`).
                let inner = detected.trim_matches(['[', ']']);
                section = Some(inner.to_string());
                continue;
            }
            if detected.is_empty() || detected.starts_with('#') {
                continue;
            }
            // importlib `quoted_marker` partitions the section on
            // the first `:`: an empty extra with markers gates on
            // the markers alone (`[:marker]`); an empty extra and
            // empty markers (`[]`, `[:]`) is no condition at all.
            let (sec_extra, sec_markers) = match &section {
                Some(sec) => match sec.split_once(':') {
                    Some((n, m)) => (n, m),
                    None => (sec.as_str(), ""),
                },
                None => ("", ""),
            };
            // Whitespace-only section markers synthesize an
            // empty marker expression (`( ) and extra == ...`),
            // which packaging rejects: the requirement drops.
            if section.is_some()
                && !sec_markers.is_empty()
                && Self::python_strip(sec_markers).is_empty()
            {
                continue;
            }
            // A section marker that does not parse in the form
            // importlib synthesizes makes the requirement
            // packaging-invalid: named sections wrap it as
            // `(markers) and extra == "<section>"` (which also
            // covers a quote or trailing backslash in the
            // section name), `[:marker]` appends it unwrapped.
            if section.is_some() && !sec_markers.is_empty() {
                let synthesized = if sec_extra.is_empty() {
                    sec_markers.to_string()
                } else {
                    format!("({sec_markers}) and extra == \"{sec_extra}\"")
                };
                if !marker::is_valid(&synthesized) {
                    continue;
                }
            } else if section.is_some()
                && !sec_extra.is_empty()
                && !marker::is_valid(&format!("extra == \"{sec_extra}\""))
            {
                continue;
            }
            let Some(mut req) = Self::split_marker_opt(line) else {
                continue;
            };
            // `[:marker]` appends the marker as a second `;`
            // part in importlib: with a marker of its own the
            // requirement is packaging-invalid and drops;
            // without one it carries the section marker, holds
            // or not (the leftover check still sees it).
            if section.is_some() && sec_extra.is_empty() && !sec_markers.is_empty() {
                if req.marker.is_some() {
                    continue;
                }
                req.marker = Some(sec_markers.to_string());
            }
            // Synthesize `extra == "<section>"` for named sections, matching
            // `importlib.metadata`: `[extra]` → `extra == "extra"`,
            // `[extra:marker]` → `(marker) and extra == "extra"`;
            // empty markers (`[extra:]`) add no marker condition.
            if section.is_some() && !sec_extra.is_empty() {
                let name = sec_extra;
                let marker = (!sec_markers.is_empty()).then_some(sec_markers);
                let extra_marker = format!("extra == \"{name}\"");
                // The reference (`_convert_egg_info_reqs_to_simple_reqs`)
                // appends the section condition as a second `;`-part to the
                // requirement verbatim, so a requirement that already carries
                // a marker keeps it first: `req; req-marker; (section-marker)
                // and extra == "name"`. The port stores the post-first-`;`
                // text verbatim instead of merging everything with `and`.
                // NB: the stored marker can be syntactically invalid PEP 508
                // (two `;` parts, matching the reference verbatim append).
                // Fine only because `marker_holds` is the sole consumer and
                // bails on `contains("extra")` before parsing; a future real
                // marker parser would choke on it.
                req.marker = match (&req.marker, marker) {
                    (Some(existing), Some(m)) => {
                        Some(format!("{existing}; ({m}) and {extra_marker}"))
                    }
                    (Some(existing), None) => Some(format!("{existing}; {extra_marker}")),
                    (None, Some(m)) => Some(format!("({m}) and {extra_marker}")),
                    (None, None) => Some(extra_marker),
                };
            }
            // A section marker carrying whitespace packaging
            // rejects makes the whole requirement invalid, as a
            // whitespace-invalid marker on the line itself does.
            if let Some(m) = &req.marker
                && !Self::marker_whitespace_valid(m)
            {
                continue;
            }
            out.push(req);
        }
        out
    }

    /// Python `str.strip`: Unicode whitespace plus U+001C..U+001F,
    /// which Rust `trim` (Unicode White_Space) does not remove.
    fn python_strip(s: &str) -> &str {
        python_strip(s)
    }

    /// Python `str.splitlines`: also splits on U+000B, U+000C,
    /// U+001C..U+001E, U+0085, U+2028, U+2029 and a lone CR,
    /// where Rust `lines` splits only on LF and CRLF.
    fn python_splitlines(content: &str) -> Vec<&str> {
        let mut out = Vec::new();
        let mut start = 0;
        let mut chars = content.char_indices().peekable();
        while let Some((i, c)) = chars.next() {
            let boundary = match c {
                '\n'
                | '\u{b}'
                | '\u{c}'
                | '\u{1c}'..='\u{1e}'
                | '\u{85}'
                | '\u{2028}'
                | '\u{2029}' => Some(i + c.len_utf8()),
                '\r' => Some(match chars.peek() {
                    Some(&(j, '\n')) => {
                        chars.next();
                        j + 1
                    }
                    _ => i + 1,
                }),
                _ => None,
            };
            if let Some(end) = boundary {
                out.push(&content[start..i]);
                start = end;
            }
        }
        if start < content.len() {
            out.push(&content[start..]);
        }
        out
    }

    fn is_python_whitespace(c: char) -> bool {
        c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
    }

    /// The `@` of a `name[extras] @ url` head, when the prefix
    /// has that shape (no specifier operator, brackets closed).
    fn url_at(head: &str) -> Option<usize> {
        head.find('@').filter(|&at| {
            let prefix = head[..at].trim_matches([' ', '\t']);
            !prefix.is_empty()
                && !prefix.contains(['<', '>', '=', '!', '~', '(', '@'])
                && (!prefix.contains('[') || prefix.ends_with(']'))
        })
    }

    /// Whether every non-space/tab Python whitespace character in
    /// a requirement head sits where packaging allows it: after a
    /// complete specifier operator (outside extras brackets,
    /// before a version), or inside a URL token.
    fn head_whitespace_valid(head: &str) -> bool {
        let url_at = Self::url_at(head);
        for (i, c) in head.char_indices() {
            if !Self::is_python_whitespace(c) || matches!(c, ' ' | '\t') {
                continue;
            }
            if url_at.is_some_and(|at| i > at) {
                continue;
            }
            // A whitespace run after the operator is one gap:
            // `>= \u{a0}1` is as valid as `>=\u{a0}1`. The
            // operator must be complete and outside brackets, and
            // a version must follow (`>\u{a0}=1` splits it).
            let before = head[..i].trim_end_matches(Self::is_python_whitespace);
            // A folding newline after a specifier comma or the
            // legacy parenthesis is the pinned folded-specifier
            // leniency (`foo (>=1.0,` + fold + `<2.0)`); other
            // non-space/tab whitespace there stays invalid.
            if c == '\n'
                && before.ends_with(',')
                && head[..i].matches('(').count() > head[..i].matches(')').count()
            {
                continue;
            }
            let after = head[i..].trim_start_matches(Self::is_python_whitespace);
            let in_brackets = before.matches('[').count() > before.matches(']').count();
            if !in_brackets
                && (before.ends_with("===")
                    || (!after.is_empty()
                        && after.chars().next().is_some_and(|v| v.is_alphanumeric())
                        && ["==", ">=", "<=", "!=", "~=", ">", "<"]
                            .iter()
                            .any(|op| before.ends_with(op))))
            {
                continue;
            }
            return false;
        }
        true
    }

    /// Whether a marker carries no non-space/tab Python
    /// whitespace outside quoted strings, which packaging
    /// rejects in a marker.
    fn marker_whitespace_valid(marker: &str) -> bool {
        let mut quote: Option<char> = None;
        for c in marker.chars() {
            match quote {
                Some(q) => {
                    // A backslash does not escape the delimiter
                    // for tokenisation (see marker::parse_quoted).
                    if c == q {
                        quote = None;
                    }
                }
                None => {
                    if matches!(c, '\'' | '"') {
                        quote = Some(c);
                    } else if Self::is_python_whitespace(c) && !matches!(c, ' ' | '\t') {
                        return false;
                    }
                }
            }
        }
        // An unterminated quoted string is invalid for packaging.
        quote.is_none()
    }

    /// Packaging name/extras shape: identifier
    /// `\b[A-Z0-9][A-Z0-9._-]*\b` — a trailing `_` is a word
    /// character and stays part of the name, a trailing `.` or
    /// `-` does not.
    fn packaging_name_valid(name: &str) -> bool {
        let bytes = name.as_bytes();
        !bytes.is_empty()
            && bytes[0].is_ascii_alphanumeric()
            && (bytes[bytes.len() - 1].is_ascii_alphanumeric() || bytes[bytes.len() - 1] == b'_')
            && bytes
                .iter()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
    }

    /// Release segment count of a syntactically valid version
    /// (epoch and pre/post/dev/local stripped).
    fn release_segment_count(version: &str) -> usize {
        let core = version.split('+').next().unwrap_or("");
        let core = core.strip_prefix(['v', 'V']).unwrap_or(core);
        let core = core.split_once('!').map_or(core, |(_, rest)| rest);
        let release: String = core
            .chars()
            .take_while(|c| c.is_ascii_digit() || *c == '.')
            .collect();
        release
            .trim_end_matches('.')
            .split('.')
            .filter(|seg| !seg.is_empty())
            .count()
    }

    /// Strict PEP 440 version syntax, for versions whose
    /// segments overflow the numeric parser. `plain` requires a
    /// bare release (wildcard prefix).
    fn version_syntax_valid(version: &str, plain: bool) -> bool {
        let core = version.split('+').next().unwrap_or("");
        // Packaging's PEP 440 pattern: dot-only release
        // segments, ordered pre/post/dev groups, single
        // separators, single leading `v`.
        static PLAIN_RE: OnceLock<Regex> = OnceLock::new();
        static FULL_RE: OnceLock<Regex> = OnceLock::new();
        let re = if plain {
            PLAIN_RE.get_or_init(|| {
                Regex::new(r"(?i)^v?(?:[0-9]+!)?[0-9]+(?:\.[0-9]+)*$").expect("static")
            })
        } else {
            FULL_RE.get_or_init(|| {
                Regex::new(r"(?i)^v?(?:[0-9]+!)?[0-9]+(?:\.[0-9]+)*(?:[-_.]?(?:a|alpha|b|beta|rc|c|pre|preview)[-_.]?[0-9]*)?(?:-(?:[0-9]+)|[-_.]?(?:post|rev|r)[-_.]?[0-9]*)?(?:[-_.]?dev[-_.]?[0-9]*)?$").expect("static")
            })
        };
        re.is_match(core).unwrap_or(false)
    }

    /// One specifier clause (`>=1.0`, `==1.*`, `===foo`).
    fn specifier_clause_valid(clause: &str) -> bool {
        let clause = clause.trim_matches(Self::is_python_whitespace);
        let Some(op) = ["===", "==", "!=", "<=", ">=", "~=", "<", ">"]
            .iter()
            .find(|op| clause.starts_with(**op))
        else {
            return false;
        };
        let version = python_strip(&clause[op.len()..]);
        if *op != "===" && !version.is_ascii() {
            return false;
        }
        if *op == "===" {
            // Arbitrary equality: any single token, empty allowed.
            return !version
                .chars()
                .any(|c| Self::is_python_whitespace(c) || c == ')');
        }
        if version.is_empty() || version.chars().any(|c| matches!(c, ' ' | '\t')) {
            return false;
        }
        // Release segments are dot-separated; `_` only
        // separates a pre/post/dev label from its number, or
        // local segments. `pep440_parse` normalises `_` for
        // comparison, so validity must reject digit-`_`-digit
        // in the public part before either parse path.
        let public = version.split('+').next().unwrap_or("");
        if public
            .as_bytes()
            .windows(3)
            .any(|w| w[0].is_ascii_digit() && w[1] == b'_' && w[2].is_ascii_digit())
        {
            return false;
        }
        if let Some(prefix) = version.strip_suffix(".*") {
            // Wildcard only for ==/!=, on a plain release prefix.
            return matches!(*op, "==" | "!=")
                && !prefix.contains('+')
                && (pep440_parse(prefix).is_some_and(|v| {
                    v.pre().is_none() && v.post().is_none() && v.dev().is_none()
                }) || Self::version_syntax_valid(prefix, true));
        }
        if version.contains(".*") {
            return false;
        }
        // A local segment is only allowed for ==/!=.
        if let Some((_, local)) = version.split_once('+')
            && (!matches!(*op, "==" | "!=")
                || local.is_empty()
                || !local
                    .split(['.', '_', '-'])
                    .all(|seg| !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_alphanumeric())))
        {
            return false;
        }
        match pep440_parse(version) {
            // Compatible release needs at least two segments.
            Some(parsed) => *op != "~=" || parsed.release().len() >= 2,
            // pep440_parse overflows on huge segments packaging
            // accepts; fall back to strict syntax.
            None => {
                Self::version_syntax_valid(version, false)
                    && (*op != "~=" || Self::release_segment_count(version) >= 2)
            }
        }
    }

    /// Packaging's two-layer specifier parse: a greedy
    /// SPECIFIER token (`===` token is `[^\s;)]*`, commas
    /// included) separated by comma tokens, then the collected
    /// text split on commas into clauses. This is what makes
    /// `===foo,==1` two clauses, `===foo, ==1` invalid (the
    /// token eats `foo,` and `==1` is left over), and
    /// `===foo,,==1` valid (empty clause ignored downstream).
    fn specifier_set_valid(specifier: &str) -> bool {
        let mut rest = specifier;
        let mut parsed = String::new();
        while let Some(op) = ["===", "==", "!=", "<=", ">=", "~=", "<", ">"]
            .iter()
            .find(|op| rest.starts_with(**op))
        {
            let after_op = &rest[op.len()..];
            let after_ws = after_op.trim_start_matches(Self::is_python_whitespace);
            let token_end = if *op == "===" {
                after_ws
                    .find(|c: char| Self::is_python_whitespace(c) || matches!(c, ';' | ')'))
                    .unwrap_or(after_ws.len())
            } else {
                after_ws
                    .find(|c: char| Self::is_python_whitespace(c) || matches!(c, ',' | ';' | ')'))
                    .unwrap_or(after_ws.len())
            };
            if *op != "===" && token_end == 0 {
                break;
            }
            parsed.push_str(&rest[..rest.len() - after_ws.len() + token_end]);
            rest = after_ws[token_end..].trim_start_matches([' ', '\t', '\n']);
            if let Some(after_comma) = rest.strip_prefix(',') {
                parsed.push(',');
                rest = after_comma.trim_start_matches([' ', '\t', '\n']);
                continue;
            }
            break;
        }
        if !rest.is_empty() || parsed.is_empty() {
            return false;
        }
        parsed
            .split(',')
            .filter(|clause| !clause.trim_matches(Self::is_python_whitespace).is_empty())
            .all(Self::specifier_clause_valid)
    }

    /// Whether packaging would accept the requirement at all:
    /// name/extras shape, bracket structure, specifier clauses
    /// (or a non-empty URL), and a marker that parses. Invalid
    /// requirements drop, as the reference drops them — this is
    /// what keeps splitline fragments (`w6marker>=` + U+001C +
    /// `1`) from surviving with garbage names.
    fn requirement_valid(
        head: &str,
        name: &str,
        extras: &[String],
        specifier: &str,
        marker: Option<&str>,
    ) -> bool {
        if !Self::packaging_name_valid(name)
            || !extras.iter().all(|e| Self::packaging_name_valid(e))
        {
            return false;
        }
        // Bracket structure of the extras bracket only (the one
        // right after the name): no empty extra (`[extra,]`,
        // `[,extra]`), no second extras bracket (`[extra][x]`).
        // Brackets inside a URL token or a `===` version are not
        // extras brackets and stay untouched.
        if let Some(after_name) = head.strip_prefix(name) {
            let after_name = after_name.trim_start_matches([' ', '\t']);
            if let Some(bracketed) = after_name.strip_prefix('[')
                && let Some(close) = bracketed.find(']')
            {
                let inner = &bracketed[..close];
                // Empty and whitespace-only brackets are valid
                // (`foo[]`, `foo[ ]`); an empty segment beside a
                // comma is not.
                if inner.contains(',')
                    && inner
                        .split(',')
                        .any(|e| e.trim_matches([' ', '\t']).is_empty())
                {
                    return false;
                }
                if bracketed[close + 1..]
                    .trim_start_matches([' ', '\t'])
                    .starts_with('[')
                {
                    return false;
                }
            }
        }
        let specifier = specifier.trim_matches([' ', '\t']);
        if let Some(url) = specifier.strip_prefix('@') {
            if url.trim_matches([' ', '\t']).is_empty() {
                return false;
            }
        } else if !specifier.is_empty() && !Self::specifier_set_valid(specifier) {
            return false;
        }
        // A `;`-joined marker whose tail mentions `extra` is
        // the deliberate leftover divergence (the reference
        // drops it, the port keeps it so the leftover check
        // fires); any other invalid marker drops.
        marker.is_none_or(|m| {
            marker::is_valid(m)
                || m.split_once(';')
                    .is_some_and(|(_, tail)| marker_mentions_extra(tail))
        })
    }

    /// Split `name[extras]; marker` into its parts, keeping the version
    /// specifier: `foo[bar]>=1.0` -> name `foo`, extras `["bar"]`,
    /// specifier `">=1.0"`. `None` when packaging would reject
    /// the requirement for its whitespace (`InvalidRequirement`):
    /// the reference drops such a requirement rather than
    /// trimming the whitespace away and emitting it. Packaging
    /// allows Unicode whitespace after a specifier operator and
    /// inside a URL token, and quoted whitespace in a marker.
    fn split_marker_opt(req: &str) -> Option<Requirement> {
        // A URL token runs to the next space/tab, so a `;`
        // inside it is not a marker separator; the separator is
        // space/tab then `;`, and junk between the token and it
        // is invalid. Other heads split at the first `;`.
        // The URL `@` precedes the first `;`; an `@` after it is
        // marker text, not a URL separator.
        let head_region = &req[..req.find(';').unwrap_or(req.len())];
        let (head, marker) = if let Some(at) = Self::url_at(head_region) {
            let after_at = req[at + 1..].trim_start_matches([' ', '\t']);
            let token_end = after_at.find([' ', '\t']).unwrap_or(after_at.len());
            let rest = &after_at[token_end..];
            let marker = if rest.is_empty() {
                None
            } else {
                let sep = rest.trim_start_matches([' ', '\t']);
                Some(sep.strip_prefix(';')?.to_string())
            };
            (
                req[..req.len() - rest.len()].trim_matches([' ', '\t']),
                marker,
            )
        } else {
            let mut parts = req.splitn(2, ';');
            let head = parts.next().unwrap_or("").trim_matches([' ', '\t']);
            (head, parts.next().map(str::to_string))
        };
        if !Self::head_whitespace_valid(head) {
            return None;
        }
        let (name, extras, specifier) = Self::split_head(head);
        // Space/tab only, as in the marker grammar: Unicode
        // whitespace at the marker edges stays and the parser
        // rejects it, matching packaging.
        let marker = marker.map(|m| m.trim_matches([' ', '\t']).to_string());
        if let Some(m) = &marker
            && !Self::marker_whitespace_valid(m)
        {
            return None;
        }
        if !Self::requirement_valid(head, &name, &extras, &specifier, marker.as_deref()) {
            return None;
        }
        Some(Requirement {
            name,
            marker,
            extras,
            specifier,
        })
    }

    #[cfg(test)]
    fn split_marker(req: &str) -> Requirement {
        Self::split_marker_opt(req).unwrap_or(Requirement {
            name: String::new(),
            marker: None,
            extras: Vec::new(),
            specifier: String::new(),
        })
    }

    /// One header field of a dist-info METADATA: the first of
    /// `metadata_headers`.
    fn metadata_header(content: &str, field: &str) -> Option<String> {
        Self::metadata_headers(content, field).into_iter().next()
    }

    /// All values of one header field of a dist-info METADATA:
    /// header names are matched case-insensitively, and the header
    /// block ends at the first blank line - a `Name:` or `Version:`
    /// line in the long-description body is not a header (#1177
    /// item 8). Folded continuation lines (leading whitespace)
    /// belong to the previous field and are never headers
    /// themselves.
    fn metadata_headers(content: &str, field: &str) -> Vec<String> {
        // Folded continuation lines (leading whitespace) belong
        // to the previous field: append them to its value instead
        // of dropping them, or a folded specifier loses its tail
        // and the floor/ceiling comparisons see a truncated range.
        let mut fields: Vec<(String, String)> = Vec::new();
        // The blank-line terminator is detected on the
        // Unicode-trimmed view, as the email parser sees it;
        // header names and values keep space/tab trimming only.
        // A space/tab-led line is a folded continuation, never
        // the blank separator, whatever follows the lead.
        // The email parser splits on universal newlines (LF,
        // CRLF and lone CR alike); Rust `lines()` misses lone CR.
        let mut lines: Vec<&str> = Vec::new();
        {
            // Scan terminators directly: splitting on CR/LF
            // would yield an empty piece between the two halves
            // of a CRLF, and that piece is not a blank line.
            let bytes = content.as_bytes();
            let mut start = 0;
            let mut i = 0;
            while i < bytes.len() {
                if bytes[i] == b'\n' || bytes[i] == b'\r' {
                    lines.push(&content[start..i]);
                    if bytes[i] == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
                        i += 1;
                    }
                    i += 1;
                    start = i;
                } else {
                    i += 1;
                }
            }
            if start < content.len() {
                lines.push(&content[start..]);
            }
        }
        for line in lines {
            if !line.starts_with([' ', '\t']) && python_strip(line).is_empty() {
                break;
            }
            if line.starts_with([' ', '\t']) {
                if let Some((_, value)) = fields.last_mut() {
                    // The email parser's value keeps the folding
                    // newline and the continuation indent; the
                    // importlib adapter redents it below.
                    value.push('\n');
                    value.push_str(line);
                }
                continue;
            }
            match line.split_once(':') {
                // A line that is not a header (no colon, or a
                // name character outside printable ASCII)
                // starts the body: it and everything after it
                // are not headers.
                None => break,
                Some((name, _)) if !name.bytes().all(|b| (33..=126).contains(&b)) => break,
                // Empty name: a placeholder field so a following
                // continuation appends here, not to the previous
                // real field.
                Some(("", value)) => {
                    fields.push((String::new(), value.trim_matches([' ', '\t']).to_string()))
                }
                Some((name, value)) => fields.push((
                    name.to_string(),
                    value.trim_matches([' ', '\t']).to_string(),
                )),
            }
        }
        fields
            .into_iter()
            .filter(|(name, _)| name.eq_ignore_ascii_case(field))
            .map(|(_, value)| Self::redent_header_value(&value))
            .filter(|v| !v.is_empty())
            .collect()
    }

    /// importlib `_adapters` redent: `textwrap.dedent` over the
    /// value prefixed with eight spaces. A tab-led continuation
    /// and spaces beyond eight survive; a shallow indent is
    /// stripped.
    fn redent_header_value(value: &str) -> String {
        if !value.contains('\n') {
            return value.to_string();
        }
        let prefixed = format!("        {value}");
        let lines: Vec<&str> = prefixed.split('\n').collect();
        let mut common: Option<&str> = None;
        for line in &lines {
            if line.trim_matches([' ', '\t']).is_empty() {
                continue;
            }
            let indent = &line[..line.len() - line.trim_start_matches([' ', '\t']).len()];
            common = Some(match common {
                None => indent,
                Some(prev) => {
                    let shared = prev
                        .bytes()
                        .zip(indent.bytes())
                        .take_while(|(a, b)| a == b)
                        .count();
                    &prev[..shared]
                }
            });
        }
        let common = common.unwrap_or("");
        lines
            .iter()
            .map(|line| {
                if line.trim_matches([' ', '\t']).is_empty() {
                    ""
                } else {
                    line.strip_prefix(common).unwrap_or(line)
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
            .trim_matches([' ', '\t'])
            .to_string()
    }

    /// Split a requirement head (`name[extras]specifier`) into the name,
    /// the extras and the raw version specifier. The name ends at the
    /// first specifier/bracket character (the historical charset
    /// split); extras live between `[` and the first `]`; the version
    /// specifier follows the closing bracket (`Twisted[tls]>=14.0`), so
    /// split on `]` instead of trimming a trailing one that may not be
    /// there.
    fn split_head(head: &str) -> (String, Vec<String>, String) {
        let name_end = head
            .find(|c| "<>=!~ [(,\t@".contains(c))
            .unwrap_or(head.len());
        let name = head[..name_end].trim_matches([' ', '\t']).to_string();
        // A spaced head (`name [extra] >= 1`) leaves the bracket
        // behind the space: trim before testing for it, or the
        // extras are silently dropped (#1177 item 3).
        let mut rest = head[name_end..].trim_start_matches([' ', '\t']);
        let mut extras = Vec::new();
        if let Some(bracketed) = rest.strip_prefix('[') {
            let (extra_part, after) = match bracketed.split_once(']') {
                Some((e, a)) => (e, a),
                None => (bracketed, ""),
            };
            extras = extra_part
                .split(',')
                .map(|e| e.trim_matches([' ', '\t']).to_string())
                .filter(|e| !e.is_empty())
                .collect();
            rest = after;
        }
        let mut specifier = rest.trim_matches([' ', '\t']).to_string();
        // The legacy parenthesised form: `name (>=1.0)`.
        if specifier.len() >= 2 && specifier.starts_with('(') && specifier.ends_with(')') {
            let inner = specifier[1..specifier.len() - 1].trim_matches([' ', '\t']);
            // Parentheses wrap a version specifier only, never a
            // direct URL: leave those in place so validity
            // rejects the clause.
            if !inner.starts_with('@') {
                specifier = inner.to_string();
            }
        }
        (name, extras, specifier)
    }

    /// Whether a marker holds for the missing-requirement check.
    ///
    /// The reference skips any requirement whose marker mentions
    /// `extra` (`'extra' in str(req.marker)`, checked on the
    /// decoded marker text; see `marker_mentions_extra`), so an
    /// extra marker never holds here. Any other marker is parsed
    /// and evaluated as a whole (see the `marker` module); an
    /// invalid marker does not hold.
    fn marker_holds(marker: &str, python_version: &str) -> bool {
        if marker_mentions_extra(marker) {
            return false;
        }
        Self::eval_marker_expr(marker, python_version, "")
    }

    /// Evaluate a single marker comparison, failing closed on an
    /// invalid one. Test-only: production evaluation goes through
    /// [`Self::eval_marker_expr`].
    #[cfg(test)]
    fn marker_atom_holds(atom: &str, python_version: &str, extra: &str) -> bool {
        Self::marker_atom_holds_opt(atom, python_version, extra).unwrap_or(false)
    }

    /// The tri-state form of [`Self::marker_atom_holds`].
    #[cfg(test)]
    fn marker_atom_holds_opt(atom: &str, python_version: &str, extra: &str) -> Option<bool> {
        marker::evaluate(atom, python_version, extra)
    }

    /// Evaluate a marker for the leftover-requirements check.
    ///
    /// Unlike [`Self::marker_holds`], the reference does not skip
    /// extra-marked requirements here: it evaluates the marker with the
    /// full PEP 508 environment. `extra` is never provided, so
    /// [`Self::marker_atom_holds`] evaluates `extra` comparisons against
    /// `""` (verified against `packaging.markers`).
    ///
    /// A requirement declared under a named extra also counts as
    /// declared when that extra is requested: see
    /// [`Self::marker_holds_leftover_with_extra`]. The leftover question
    /// is whether the RPM Require is backed by the project's own
    /// metadata, and a requirement the project declares under an extra
    /// is backed once the packager enables that extra — the RPM Require
    /// is the packager's statement that it is enabled. Evaluating
    /// `extra` as `""` answers a different question (does this
    /// requirement apply to the default install), and it fires on
    /// load-bearing Requires for uv-backend wheels, whose optional
    /// dependencies live under extras (fastmcp-slim, py-key-value-aio:
    /// the flagged Requires were deleted to hush the warnings, and the
    /// next rebuild died with `ModuleNotFoundError` in a dependent's
    /// `%check`). Deliberate divergence from the reference, ledgered in
    /// `data/divergences/PythonCheck.toml`.
    fn marker_holds_leftover(marker: &str, python_version: &str) -> bool {
        Self::eval_marker_expr(marker, python_version, "")
    }

    /// Whether a marker holds when the named extra is requested: the
    /// same evaluation as [`Self::marker_holds_leftover`], with `extra`
    /// bound to `extra` instead of `""`. A compound marker still has to
    /// hold as a whole, so `python_version >= "3.15" and extra ==
    /// "client"` does not count on 3.13 even with the extra requested.
    fn marker_holds_leftover_with_extra(marker: &str, python_version: &str, extra: &str) -> bool {
        Self::eval_marker_expr(marker, python_version, extra)
    }

    /// The extra names a marker gates on: the right-hand sides of
    /// `extra == "<name>"` comparisons, either operand order, skipping
    /// the empty name (`extra == ""` already holds with no extra
    /// requested). Used by the leftover check to test whether a
    /// requirement declared under an extra counts as declared once that
    /// extra is requested.
    fn extra_names_in_marker(marker: &str) -> Vec<String> {
        marker::extra_names(marker)
    }

    /// Evaluate a boolean marker expression, failing closed on
    /// an invalid one (see [`Self::eval_marker_expr_opt`]).
    fn eval_marker_expr(expr: &str, python_version: &str, extra: &str) -> bool {
        Self::eval_marker_expr_opt(expr, python_version, extra).unwrap_or(false)
    }

    /// The tri-state form of [`Self::eval_marker_expr`]: `None`
    /// when any part of the marker is invalid, so the boolean
    /// connectives cannot join an invalid comparison into a
    /// verdict. Parsing and evaluation live in the `marker`
    /// module.
    fn eval_marker_expr_opt(expr: &str, python_version: &str, extra: &str) -> Option<bool> {
        marker::evaluate(expr, python_version, extra)
    }

    /// The `python_version` marker environment, mirroring the reference:
    /// the `python(abi)` require's version wins over the default, and the
    /// version embedded in the dist-info/egg-info path wins over that.
    fn marker_python_version(
        &self,
        requires: &[crate::pkg::dep::DepInfo],
        filename: &str,
    ) -> String {
        let mut version = self.default_python.clone();
        if let Some(abi) = requires.iter().find(|r| r.name == "python(abi)")
            && let Some(v) = abi.version.as_deref()
        {
            version = v.to_string();
        }
        static SITELIB_RE: OnceLock<Regex> = OnceLock::new();
        let sitelib_re =
            SITELIB_RE.get_or_init(|| Regex::new(Self::sitelib_pattern()).expect("static regex"));
        if let Some(caps) = sitelib_re.captures(filename).ok().flatten()
            && let Some(v) = caps.get(1)
        {
            version = v.as_str().to_string();
        }
        version
    }

    /// Whether an RPM require satisfies a Python requirement name.
    fn require_satisfied(req_names: &[String], req: &Requirement, extra_names: &[String]) -> bool {
        let mut names = Self::module_names(&req.name, &req.extras);
        // extra_names arrive pre-expanded: stem variants already carry
        // the requirement's extras, so re-expanding extras over them
        // would fabricate double-extra names (`gobject-x-x`) that
        // satisfy nonsense RPM requires.
        names.extend(extra_names.iter().cloned());
        let base = names.clone();
        // pythonX-foo variants, the dotted flavour spelling
        // (`python3.13-foo`) included, as in `classify_atom`.
        for n in &base {
            names.push(format!("python\\d*(\\.\\d+)?-{}", fancy_regex::escape(n)));
        }
        // python3.12dist(foo) variants
        for n in &base {
            names.push(format!(
                r"python\d+(\.\d+)?dist\({}\)",
                fancy_regex::escape(n)
            ));
        }
        let pattern = format!(
            r"(?i)^\(?({})(\s*(==|<|<=|>|>=)\s*[\w.]+\s*)?(\s+(and|or|if|unless|else|with|without)\s+.*)?\)?\s*$",
            names.join("|")
        );
        let Ok(re) = Regex::new(&pattern) else {
            return false;
        };
        // A rich require string satisfies through ANY of its atoms,
        // not only the leading one the anchored pattern reaches
        // (#1177 item 10).
        req_names.iter().any(|r| {
            is_match(&re, r)
                || Self::split_rich_atoms(r)
                    .iter()
                    .any(|atom| is_match(&re, atom))
        })
    }
}

/// Rewrite two version strings so pep440_rs can parse them when
/// a numeric component exceeds `u64`: `packaging` compares
/// arbitrary-precision integers, pep440_rs rejects them. Every
/// numeric component (epoch, release, pre/post/dev numbers, and
/// all-digit local segments) is replaced by its rank among the
/// distinct component values in the two strings, with zero
/// keeping rank zero so release zero-padding still matches.
/// Component equality and ordering are preserved exactly, so
/// the rewritten pair compares as the original pair does.
/// Strings without an overflowing component pass through
/// unchanged.
fn rank_normalize_versions(a: &str, b: &str) -> (String, String) {
    fn components(text: &str) -> Vec<String> {
        let (head, local) = match text.split_once('+') {
            Some((head, local)) => (head, Some(local)),
            None => (text, None),
        };
        let mut out: Vec<String> = Vec::new();
        let mut run = String::new();
        for c in head.chars().chain(std::iter::once('\0')) {
            if c.is_ascii_digit() {
                run.push(c);
            } else if !run.is_empty() {
                out.push(std::mem::take(&mut run));
            }
        }
        if let Some(local) = local {
            for segment in local.split(['.', '-', '_']) {
                if !segment.is_empty() && segment.bytes().all(|b| b.is_ascii_digit()) {
                    out.push(segment.to_string());
                }
            }
        }
        out
    }
    fn normalized(run: &str) -> &str {
        let trimmed = run.trim_start_matches('0');
        if trimmed.is_empty() { "0" } else { trimmed }
    }
    fn overflows(run: &str) -> bool {
        let value = normalized(run);
        value.len() > 20 || (value.len() == 20 && value > "18446744073709551615")
    }
    let all: Vec<String> = components(a).into_iter().chain(components(b)).collect();
    if !all.iter().any(|run| overflows(run)) {
        return (a.to_string(), b.to_string());
    }
    let mut distinct: Vec<&str> = all.iter().map(|run| normalized(run)).collect();
    distinct.sort_by(|x, y| x.len().cmp(&y.len()).then_with(|| x.cmp(y)));
    distinct.dedup();
    let rank = |run: &str| -> String {
        let value = normalized(run);
        if value == "0" {
            return "0".to_string();
        }
        // Ranks start at 1 so a missing release segment (zero)
        // still sorts below every present nonzero segment.
        let position = distinct
            .iter()
            .filter(|v| **v != "0")
            .position(|v| *v == value)
            .unwrap();
        (position + 1).to_string()
    };
    fn rewrite(text: &str, rank: &dyn Fn(&str) -> String) -> String {
        let (head, local) = match text.split_once('+') {
            Some((head, local)) => (head, Some(local)),
            None => (text, None),
        };
        let mut out = String::with_capacity(text.len());
        let mut run = String::new();
        for c in head.chars().chain(std::iter::once('\0')) {
            if c.is_ascii_digit() {
                run.push(c);
            } else {
                if !run.is_empty() {
                    out.push_str(&rank(&run));
                    run.clear();
                }
                if c != '\0' {
                    out.push(c);
                }
            }
        }
        if let Some(local) = local {
            out.push('+');
            let mut segment = String::new();
            for c in local.chars().chain(std::iter::once('\0')) {
                if matches!(c, '.' | '-' | '_') || c == '\0' {
                    if !segment.is_empty() && segment.bytes().all(|b| b.is_ascii_digit()) {
                        out.push_str(&rank(&segment));
                    } else {
                        out.push_str(&segment);
                    }
                    segment.clear();
                    if c != '\0' {
                        out.push(c);
                    }
                } else {
                    segment.push(c);
                }
            }
        }
        out
    }
    (rewrite(a, &rank), rewrite(b, &rank))
}

/// Compare dotted versions: -1, 0, 1; `None` when either side is
/// not a PEP 440 version. Delegates to pep440_rs (the same parser the
/// #1024 comparisons use); the hand-rolled segment splitter it
/// replaces silently dropped non-numeric segments, so a malformed
/// marker version compared as if its bad segments did not exist.
/// Callers fail closed on `None`, matching the malformed-marker
/// policy (`packaging` rejects the version outright).
fn compare_versions(a: &str, b: &str) -> Option<i32> {
    let (a, b) = rank_normalize_versions(a, b);
    let (va, vb) = (pep440_parse(&a)?, pep440_parse(&b)?);
    Some(match va.cmp(&vb) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    })
}

/// Python `str.strip`: Unicode whitespace plus U+001C..U+001F,
/// which Rust `trim` (Unicode White_Space) does not remove.
/// Packaging's Version and specifier parsing strip Python
/// whitespace, so version operands use this, not `trim`.
fn python_strip(s: &str) -> &str {
    s.trim_matches(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c))
}

/// Parse a PEP 440 version string keeping its local segment;
/// `None` when it is not one. `pep440_parse` drops the local
/// segment (`#1024`); this one does not, for comparisons where the
/// local segment matters — a `==` / `!=` specifier built from a
/// local environment value (`"3.12" == python_version` at env
/// `3.12+foo` is false, not a match on the stripped `3.12`).
fn pep440_parse_with_local(text: &str) -> Option<Pep440Version> {
    let text = python_strip(text);
    if text.is_empty() {
        return None;
    }
    text.replace('_', ".").parse().ok()
}

/// Parse a PEP 440 version string strictly: no `_` normalisation
/// and no local-segment stripping — this is `packaging`'s validity,
/// not the port's lenient one. Used only to decide whether an
/// operand is a valid specifier for `packaging` (the guards), never
/// for the comparison itself, where the lenient parse is deliberate
/// (`1.0_1` is real in the wild; see `pep440_parse`).
fn pep440_parse_strict(text: &str) -> Option<Pep440Version> {
    let text = python_strip(text);
    if text.is_empty() {
        return None;
    }
    text.parse().ok()
}

/// Decode a quoted marker string's escapes, once, with Python
/// string-literal semantics: `packaging` runs `ast.literal_eval`
/// over the quoted token before comparing, so `'3.\x312'` is the
/// value `3.12`, not the raw source (plusky CR 6405197909
/// comment 2). The supported forms are the Python ones — `\\`,
/// `\'`, `\"`, the control escapes, `\ooo` octal, `\xhh`,
/// `\uhhhh`, `\Uhhhhhhhh`, `\N{NAME}` (case-insensitive name or
/// alias) and backslash-newline line continuation. An unknown
/// escape keeps both characters (`'\q'` is `\q`). A malformed
/// escape — `\x` without two hex digits, an out-of-range `\U`, an
/// unknown `\N` name, a trailing lone backslash — is `None`: the
/// literal does not parse, so `packaging` rejects the whole
/// marker. One deliberate residue: a lone surrogate (`'\ud800'`)
/// decodes to U+FFFD, since a Rust `String` cannot hold it — it
/// compares unequal to every pinned environment value either way.
/// Borrowed when the raw text has no backslash, the overwhelmingly
/// common case.
fn decode_marker_string(raw: &str) -> Option<Cow<'_, str>> {
    if !raw.contains('\\') {
        return Some(Cow::Borrowed(raw));
    }
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        // A trailing lone backslash does not parse.
        let esc = chars.next()?;
        match esc {
            '\\' => out.push('\\'),
            '\'' => out.push('\''),
            '"' => out.push('"'),
            'a' => out.push('\u{7}'),
            'b' => out.push('\u{8}'),
            'f' => out.push('\u{c}'),
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            'v' => out.push('\u{b}'),
            // Line continuation: the backslash and the newline
            // both vanish (LF, CR and CRLF forms).
            '\n' => {}
            '\r' => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
            }
            // Octal: one to three digits, the value is the code
            // point (`\165` is `u`, `\08` is NUL then `8`).
            '0'..='7' => {
                let mut value = esc.to_digit(8).unwrap();
                for _ in 0..2 {
                    match chars.peek().and_then(|c| c.to_digit(8)) {
                        Some(digit) => {
                            value = value * 8 + digit;
                            chars.next();
                        }
                        None => break,
                    }
                }
                out.push(char::from_u32(value).unwrap());
            }
            'x' => out.push(decode_hex_escape(&mut chars, 2)?),
            'u' => out.push(decode_hex_escape(&mut chars, 4)?),
            'U' => out.push(decode_hex_escape(&mut chars, 8)?),
            'N' => {
                if chars.next() != Some('{') {
                    return None;
                }
                let mut name = String::new();
                loop {
                    match chars.next()? {
                        '}' => break,
                        c => name.push(c),
                    }
                }
                // Python's name lookup is case-insensitive;
                // canonical names are uppercase.
                out.push(unicode_names2::character(&name.to_ascii_uppercase())?);
            }
            // Unknown escape: both characters stay, as written.
            other => {
                out.push('\\');
                out.push(other);
            }
        }
    }
    Some(Cow::Owned(out))
}

/// The character for a `\xhh` / `\uhhhh` / `\Uhhhhhhhh` escape:
/// exactly `digits` hex digits, the value is the code point.
/// `None` on a short or non-hex digit run or an out-of-range
/// value; a lone surrogate decodes to U+FFFD (see
/// [`decode_marker_string`]).
fn decode_hex_escape(
    chars: &mut std::iter::Peekable<std::str::Chars<'_>>,
    digits: usize,
) -> Option<char> {
    let mut value: u32 = 0;
    for _ in 0..digits {
        value = value * 16 + chars.next()?.to_digit(16)?;
    }
    if (0xd800..0xe000).contains(&value) {
        return Some(char::REPLACEMENT_CHARACTER);
    }
    char::from_u32(value)
}

/// Whether a marker mentions `extra`, mirroring the reference's
/// `'extra' in str(req.marker)`: `packaging` renders the marker
/// with quoted values decoded, so an escaped spelling mentions
/// it too — `'' == '\x65xtra'` and `sys_platform != 'extr\x61'`
/// both render with `extra` in the text. The raw substring check
/// alone misses those, and the decoded comparison then holds and
/// emits where the reference skips. Only quoted text changes
/// under decoding, so each quoted span is decoded and the whole
/// text re-checked; a malformed escape keeps its raw span (the
/// evaluator rejects the marker either way).
fn marker_mentions_extra(marker: &str) -> bool {
    if marker.contains("extra") {
        return true;
    }
    if !marker.contains('\\') {
        return false;
    }
    let mut decoded = String::with_capacity(marker.len());
    let mut rest = marker;
    while let Some(start) = rest.find(['"', '\'']) {
        decoded.push_str(&rest[..start]);
        let quote = rest[start..].chars().next().unwrap();
        let after = &rest[start + quote.len_utf8()..];
        match after.find(quote) {
            Some(end) => {
                decoded.push(quote);
                match decode_marker_string(&after[..end]) {
                    Some(value) => decoded.push_str(&value),
                    None => decoded.push_str(&after[..end]),
                }
                decoded.push(quote);
                rest = &after[end + quote.len_utf8()..];
            }
            None => {
                decoded.push_str(&rest[start..]);
                rest = "";
            }
        }
    }
    decoded.push_str(rest);
    decoded.contains("extra")
}

/// Compare two PEP 440 versions keeping their local segments;
/// `None` when either side is not one. `compare_versions` strips
/// locals; this one does not.
fn compare_versions_with_local(a: &str, b: &str) -> Option<i32> {
    let (a, b) = rank_normalize_versions(a, b);
    let (va, vb) = (pep440_parse_with_local(&a)?, pep440_parse_with_local(&b)?);
    Some(match va.cmp(&vb) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    })
}

/// Parse a PEP 440 version string; `None` when it is not one.
/// Delegates to pep440_rs; rpmcrab's own boundary stays here: the
/// local segment is dropped for comparison (#1024 §3.2/§3.3 — a `+git`
/// suffix on an equal base is quiet), and `_` separators are
/// normalised to `.` first — PEP 440 treats them as equivalent, but
/// pep440_rs rejects underscore-separated versions (`1.0_1` is real
/// in the wild). The local segment is stripped before the
/// normalisation so a `+local_1` suffix cannot leak into the public part.
fn pep440_parse(text: &str) -> Option<Pep440Version> {
    let text = python_strip(text);
    if text.is_empty() {
        return None;
    }
    let text = text.split('+').next().unwrap_or("");
    text.replace('_', ".").parse().ok()
}

/// Whether two PEP 440 versions share the same public version:
/// same epoch and the same release segments, zero-padded (`3.12`
/// and `3.12.0` are the same public version; `3.12a1` and
/// `3.12.post1` are pre/post-releases OF `3.12`, not of `3.11`).
fn pep440_same_public(a: &Pep440Version, b: &Pep440Version) -> bool {
    if a.epoch() != b.epoch() {
        return false;
    }
    let (ra, rb) = (a.release(), b.release());
    let len = ra.len().max(rb.len());
    (0..len).all(|i| ra.get(i).copied().unwrap_or(0) == rb.get(i).copied().unwrap_or(0))
}

/// Whether a PEP 440 version is exactly zero: epoch 0, an all-zero
/// release, and no pre/post/dev segment.
fn pep440_is_zero(v: &Pep440Version) -> bool {
    v.epoch() == 0
        && v.release().iter().all(|&n| n == 0)
        && v.pre().is_none()
        && v.post().is_none()
        && v.dev().is_none()
}

/// Normalise an RPM version into PEP 440 space for the #1024
/// comparisons: `~` introduces a pre-release segment and `^` a
/// post-release one, the epoch comes from the header, and any
/// segment that is not PEP 440-shaped (letters fused into a release
/// segment, e.g. `1.2a1` snapshot suffixes) keeps the string
/// unparsable rather than guessing — the caller then stays quiet.
fn rpm_to_pep440(version: &str, epoch: Option<i64>) -> Option<Pep440Version> {
    let epoch_prefix = match epoch {
        Some(e) if e > 0 => format!("{e}!"),
        _ => String::new(),
    };
    let mut out = String::with_capacity(version.len() + 8);
    out.push_str(&epoch_prefix);
    let mut chars = version.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            // `~` marks what follows as a pre-release of the version
            // in front of it. A letter segment after it is the
            // pre-release itself (`1.0~rc1` is `1.0rc1`), so the
            // marker contributes nothing; a bare number after it is
            // a snapshot counter and becomes a dev segment
            // (`5.0~1` is `5.0.dev1`).
            '~' => {
                if chars.peek().is_some_and(|n| n.is_ascii_digit()) {
                    out.push_str(".dev");
                }
            }
            '^' => {
                // `^` needs a release in front of it to post-date; at
                // the start it is not a version. The generator
                // spelling repeats the marker (`2.9^post0`): consume
                // a literal `post` after the caret instead of
                // emitting it twice.
                if out.len() == epoch_prefix.len() {
                    return None;
                }
                out.push_str(".post");
                let rest: String = chars.clone().collect();
                if rest
                    .get(..4)
                    .is_some_and(|head| head.eq_ignore_ascii_case("post"))
                {
                    for _ in 0..4 {
                        chars.next();
                    }
                }
            }
            _ => out.push(c),
        }
    }
    pep440_parse(&out)
}

impl Check for PythonCheck {
    fn name(&self) -> &'static str {
        "PythonCheck"
    }

    fn check_binary(&mut self, pkg: &Pkg, _config: &Config, out: &mut Filter) {
        self.pyc_version = None;
        static EGG_INFO_RE: OnceLock<Regex> = OnceLock::new();
        static PYC_RE: OnceLock<Regex> = OnceLock::new();
        let egg_info_re =
            EGG_INFO_RE.get_or_init(|| Regex::new(r".*egg-info$").expect("static regex"));
        let pyc_re = PYC_RE.get_or_init(|| Regex::new(r"cpython-(\d+)").expect("static regex"));
        let file_names: Vec<&str> = pkg.files.iter().map(|f| f.name.as_str()).collect();
        let mut dist_infos: Vec<DistInfo> = Vec::new();

        for pkgfile in &pkg.files {
            let filename = pkgfile.name.as_str();

            // AbstractCheck.py:45 drops ghosts from the dispatch list, and
            // files_re is `.*` here, so this is the only filter: a ghost
            // site-packages tests/ or doc/ directory is never inspected.
            if pkg.ghost_files.contains(&pkgfile.name) {
                continue;
            }
            self.checked_files += 1;

            if filename.ends_with("egg-info/requires.txt") {
                let content = pkg.read_file(filename);
                let python_version = self.marker_python_version(&pkg.requires, filename);
                let reqs = Self::parse_requirements(&content, false, &python_version);
                let dir = filename
                    .rsplit_once('/')
                    .map(|(d, _)| d.to_string())
                    .unwrap_or_default();
                let dist_name = Self::egg_info_dist_name(&dir);
                dist_infos.push(DistInfo {
                    reqs,
                    python_version,
                    dir,
                    dist_name,
                    metadata_version: None,
                });
                continue;
            }
            if filename.ends_with("dist-info/METADATA") {
                let content = pkg.read_file(filename);
                let python_version = self.marker_python_version(&pkg.requires, filename);
                let reqs = Self::parse_requirements(&content, true, &python_version);
                let dir = filename
                    .rsplit_once('/')
                    .map(|(d, _)| d.to_string())
                    .unwrap_or_default();
                let dist_name = Self::metadata_header(&content, "Name");
                let metadata_version = Self::metadata_header(&content, "Version");
                dist_infos.push(DistInfo {
                    reqs,
                    python_version,
                    dir,
                    dist_name,
                    metadata_version,
                });
                continue;
            }
            if is_match(egg_info_re, filename) {
                // The legacy distutils layout is a plain file named
                // `*.egg-info`; the reference flags it with `is_file()`.
                let full = Path::new(pkg.dir_name()).join(filename.trim_start_matches('/'));
                if full.is_file() {
                    add_info(
                        out,
                        Level::Warning,
                        pkg,
                        "python-egg-info-distutils-style",
                        &[filename],
                    );
                }
                continue;
            }

            for &(ref re, key) in Self::warn_paths() {
                if is_match(re, filename) {
                    if key == "doc" {
                        let module_file = format!("{filename}/__init__.py");
                        if file_names.contains(&module_file.as_str()) {
                            continue;
                        }
                        add_info(
                            out,
                            Level::Warning,
                            pkg,
                            "python-doc-in-package",
                            &[filename],
                        );
                    } else {
                        add_info(
                            out,
                            Level::Warning,
                            pkg,
                            "python-sphinx-doctrees-leftover",
                            &[filename],
                        );
                    }
                }
            }
            for &(ref re, key) in Self::err_paths() {
                if is_match(re, filename) {
                    let finding = match key {
                        "tests" => "python-tests-in-site-packages",
                        "doc" => "python-doc-in-site-packages",
                        _ => "python-src-in-site-packages",
                    };
                    add_info(out, Level::Error, pkg, finding, &[filename]);
                }
            }

            // A .pyc under /usr/share/doc is documentation payload, not
            // importable code: no interpreter loads a doc-tree __pycache__,
            // so a version mismatch there is a docs-build cache compiled
            // under the build host interpreter, not a mixed-interpreter
            // shipment. Such files neither set nor break the expectation.
            if filename.ends_with(".pyc")
                && !filename.starts_with("/usr/share/doc/")
                && let Some(caps) = pyc_re.captures(filename).ok().flatten()
            {
                let version = caps.get(1).map(|m| m.as_str().to_string());
                match (&self.pyc_version, version) {
                    (None, Some(v)) => self.pyc_version = Some(v),
                    (Some(expected), Some(v)) if expected != &v => {
                        add_info(
                            out,
                            Level::Warning,
                            pkg,
                            "python-pyc-multiple-versions",
                            &["expected:", expected, filename],
                        );
                    }
                    _ => {}
                }
            }
        }

        // Provider metadata (#481b), file-list part: the exact module
        // paths this package ships under site-packages, from its own
        // file list. Some providers ship no dist-info at all
        // (python313-opencv ships a bare `cv2.*.so`), so this is the
        // only attribution evidence for them — the same evidence
        // `RECORD` carries, read from the RPM header instead.
        let pkg_key = Self::package_key(&pkg.name);
        for module in Self::site_packages_module_paths(pkg) {
            self.provider_modules.push((module, pkg_key.clone()));
        }
        if dist_infos.is_empty() {
            return;
        }
        // `python-missing-require` is judged only once every dist-info
        // of the package is known: a declared requirement is also
        // satisfied by a distribution the package itself ships in the
        // same Python tree — vendored and bundled distributions carry
        // no `python3.Xdist()` Provides for the own-Provides credit in
        // `require_satisfaction` to see (setuptools' `_vendor` tree,
        // rpmlint-mini's bundled tree).
        let shipped: Vec<(String, String)> = dist_infos
            .iter()
            .filter_map(|di| {
                di.dist_name
                    .as_ref()
                    .map(|n| (pep503(n), Self::python_tree_key(&di.dir)))
            })
            .collect();
        for di in &dist_infos {
            self.check_missing_requirements(
                pkg,
                out,
                &di.reqs,
                &di.python_version,
                &shipped,
                &Self::python_tree_key(&di.dir),
            );
        }
        // Dist-info version coherence (#1024 §3.2): the package's own
        // dist-info version against the RPM version.
        for di in &dist_infos {
            self.check_dist_info_version(pkg, out, di);
        }
        // Provider metadata (#481b), dist-info part: this package's
        // dist-infos state which module paths they ship, so another
        // package's leftover can be attributed when its code imports
        // one of them. Recorded for every package with dist-infos,
        // whether or not the package itself has leftover candidates.
        for di in &dist_infos {
            let modules = Self::dist_module_paths(pkg, di);
            if modules.is_empty() {
                continue;
            }
            let mut keys: Vec<String> = Vec::new();
            if let Some(name) = &di.dist_name {
                keys.push(pep503(name));
            }
            keys.push(pkg_key.clone());
            for module in modules {
                for key in &keys {
                    self.provider_modules.push((module.clone(), key.clone()));
                }
            }
        }
        // Leftover candidates (#481a): computed once per package over
        // the union of all its dist-infos, then deferred — the import
        // suppression (#481b) needs the whole run's provider metadata,
        // which only exists in `after_checks`. A package that ships no
        // Python code at all (a metadata-only metapackage, #481c) never
        // produces candidates: its Requires are its entire content.
        let refs: Vec<(&[Requirement], &str)> = dist_infos
            .iter()
            .map(|d| (d.reqs.as_slice(), d.python_version.as_str()))
            .collect();
        let candidates = Self::leftover_require_strings(&pkg.req_names, &refs, &self.module_stems);
        if !candidates.is_empty() && Self::package_has_code(pkg) {
            self.leftover_packages.push(LeftoverPackage {
                name: pkg.name.clone(),
                arch: pkg.arch.clone(),
                imports: Self::scan_imports(pkg),
                candidates,
            });
        }
    }

    fn export_state(&mut self) -> Option<Box<dyn std::any::Any + Send>> {
        Some(Box::new(PythonLeftoverState {
            packages: std::mem::take(&mut self.leftover_packages),
            provider_modules: std::mem::take(&mut self.provider_modules),
        }))
    }

    fn import_state(&mut self, state: Box<dyn std::any::Any + Send>) {
        if let Ok(state) = state.downcast::<PythonLeftoverState>() {
            self.leftover_packages.extend(state.packages);
            self.provider_modules.extend(state.provider_modules);
        }
    }

    fn after_checks(&mut self, _config: &Config, out: &mut Filter) {
        // Dotted module path -> the provider keys shipping exactly
        // that path.
        let mut providers: HashMap<String, HashSet<String>> = HashMap::new();
        for (module, key) in &self.provider_modules {
            providers
                .entry(module.clone())
                .or_default()
                .insert(key.clone());
        }
        for lp in &self.leftover_packages {
            for req in &lp.candidates {
                if Self::leftover_suppressed(req, &lp.imports, &providers) {
                    continue;
                }
                out.add_info(make_finding(
                    &lp.name,
                    &lp.arch,
                    Level::Warning,
                    "python-leftover-require",
                    vec![req.clone()],
                    None,
                ));
            }
        }
    }

    fn reset(&mut self) {
        self.checked_files = 0;
        self.leftover_packages.clear();
        self.provider_modules.clear();
    }

    fn checked_files(&self) -> Option<usize> {
        Some(self.checked_files)
    }
}

static PYTHON_NAME_RE: OnceLock<Regex> = OnceLock::new();

/// How a declared requirement is met by the package (#1024 §3.1).
enum Satisfaction {
    Satisfied,
    /// Met only by bare `python-<name>` Require(s); carries the
    /// first such require string for the finding detail.
    BareOnly(String),
    Missing,
}

/// How the require strings classify against a requirement's variants.
enum MatchClass {
    Full,
    BareOnly(String),
    Unknown,
}

/// One require atom's shape against a requirement's variants.
enum AtomMatch {
    Full,
    Bare,
}

/// The floor state of one RPM require leaf (#1177 item 2): a leaf
/// carrying a version constraint whose value yields no usable
/// floor is `Versioned`, never `Unversioned` - only a leaf with
/// no version constraint at all is unversioned.
enum LeafFloor {
    /// No version constraint on the leaf.
    Unversioned,
    /// A version constraint is present but yields no usable floor
    /// (an upper bound only, or a version that does not parse).
    Versioned,
    /// A usable floor.
    Floor(Pep440Version),
}

/// An upper bound on a version range: its value, and whether the
/// bound itself is admitted (`<=`, an exact pin) or excluded (`<`).
#[derive(Clone)]
struct CeilingBound {
    version: Pep440Version,
    inclusive: bool,
    text: String,
}

/// The ceiling state of one RPM require leaf, the mirror of
/// `LeafFloor`: a leaf whose constraint yields no usable ceiling
/// (a lower bound only, or an upper-bound version that does not
/// parse) is `Versioned`; only a leaf with no version constraint
/// at all is `Unversioned`.
enum LeafCeiling {
    /// No version constraint on the leaf.
    Unversioned,
    /// A version constraint is present but yields no usable ceiling.
    Versioned,
    /// A usable ceiling.
    Ceiling(CeilingBound),
}

/// Order two ceilings by restrictiveness: the lower version is the
/// more restrictive bound, and at equal versions the exclusive
/// bound is more restrictive than the inclusive one.
fn ceiling_cmp(a: &CeilingBound, b: &CeilingBound) -> std::cmp::Ordering {
    a.version
        .cmp(&b.version)
        .then(match (a.inclusive, b.inclusive) {
            (false, true) => std::cmp::Ordering::Less,
            (true, false) => std::cmp::Ordering::Greater,
            _ => std::cmp::Ordering::Equal,
        })
}

impl PythonCheck {
    /// `python-missing-require`: declared requirements the RPM requires
    /// do not satisfy. A requirement met only by a bare `python-<name>`
    /// Require is reported as `python-unflavoured-require` instead
    /// (#1024 §3.1), and every kept requirement also goes through the
    /// floor comparison (`python-require-floor-below-metadata` and
    /// `python-require-unversioned-despite-metadata-floor`, #1024
    /// §3.3).
    fn check_missing_requirements(
        &self,
        pkg: &Pkg,
        out: &mut Filter,
        reqs: &[Requirement],
        python_version: &str,
        shipped: &[(String, String)],
        tree: &str,
    ) {
        // The reference returns early when the distribution declares no
        // requirements; without the guard every pythonX-* require would be
        // reported as leftover.
        if reqs.is_empty() {
            return;
        }
        for req in reqs {
            if req.name.is_empty() {
                continue;
            }
            if let Some(m) = &req.marker
                && !Self::marker_holds(m, python_version)
            {
                continue;
            }
            match self.require_satisfaction(pkg, req, shipped, tree) {
                Satisfaction::Satisfied => {}
                Satisfaction::BareOnly(bare) => {
                    add_info(
                        out,
                        Level::Warning,
                        pkg,
                        "python-unflavoured-require",
                        &[&bare],
                    );
                }
                Satisfaction::Missing => {
                    add_info(
                        out,
                        Level::Warning,
                        pkg,
                        "python-missing-require",
                        &[&req.name],
                    );
                }
            }
            self.check_require_floor(pkg, out, req);
            self.check_require_ceiling(pkg, out, req);
        }
    }

    /// How a declared requirement is met by the package itself (#1024
    /// §3.1): by one of its own `python3.Xdist()` Provides, by a
    /// flavoured or dist-spelled RPM Require, only by a bare
    /// `python-<name>` Require, or not at all.
    fn require_satisfaction(
        &self,
        pkg: &Pkg,
        req: &Requirement,
        shipped: &[(String, String)],
        tree: &str,
    ) -> Satisfaction {
        let mut variants = Self::module_names(&req.name, &req.extras);
        // Distro stem equivalences (`PythonModuleStems`): each stem is
        // an additional name variant, judged through the same anchored
        // forms as the declared name itself.
        let stems = self.stem_variants(&req.name, &req.extras);
        variants.extend(stems.iter().cloned());
        // The package's own `python3.Xdist()` Provides satisfy: the
        // reference ignores them, so a package shipping the very dist
        // it declares a requirement on (python313-ua-parser on
        // `ua-parser-builtins`) warned on itself. The comparison is
        // PEP 503: `-`, `_` and `.` are the same separator in a
        // distribution name.
        let own_provides = pkg.provides.iter().flat_map(|p| p.leaves()).any(|leaf| {
            Self::dist_provide_inner(&Self::leaf_capability(&leaf))
                .is_some_and(|inner| variants.iter().any(|v| pep503(v) == pep503(inner)))
        });
        if own_provides {
            return Satisfaction::Satisfied;
        }
        // A distribution the package itself ships in the same Python
        // tree satisfies the requirement: vendored and bundled
        // dist-infos generate no `python3.Xdist()` Provides, but the
        // named distribution is present in the tree the requirement
        // was declared for.
        if shipped
            .iter()
            .any(|(name, t)| *name == pep503(&req.name) && t == tree)
        {
            return Satisfaction::Satisfied;
        }
        let class = Self::classify_matches(pkg, &variants);
        if !Self::require_satisfied(&pkg.req_names, req, &stems)
            && matches!(class, MatchClass::Unknown)
        {
            return Satisfaction::Missing;
        }
        match class {
            MatchClass::Full | MatchClass::Unknown => Satisfaction::Satisfied,
            MatchClass::BareOnly(bare) => Satisfaction::BareOnly(bare),
        }
    }

    /// Classify how the package's requires match a requirement's
    /// name variants, per `or` branch as the floor comparison
    /// judges them: a branch whose matching leaves are all bare
    /// `python-<name>` atoms is a bare branch, and one bare branch
    /// makes the match bare-only however fully shaped a sibling
    /// branch is (an alternative that resolves through the bare
    /// name guarantees no flavour); a branch mixing bare and
    /// fully-shaped matching leaves counts as fully shaped. With
    /// no bare branch, any fully-shaped branch (the name itself, a
    /// `python<digits>-` flavour name, a `python3.Xdist()` spelling)
    /// makes the match full. Shapes no branch classifies leave the
    /// match `Unknown`, and the caller keeps the historical
    /// satisfied verdict — the bare-only demotion must never invent
    /// a finding.
    fn classify_matches(pkg: &Pkg, variants: &[String]) -> MatchClass {
        let mut bare: Option<String> = None;
        let mut any_full = false;
        for dep in pkg.requires.iter().chain(&pkg.prereq) {
            for branch in Self::require_branches(dep) {
                let mut branch_full = false;
                let mut branch_bare = false;
                for leaf in &branch {
                    match Self::classify_atom(&Self::leaf_capability(leaf), variants) {
                        Some(AtomMatch::Full) => branch_full = true,
                        Some(AtomMatch::Bare) => branch_bare = true,
                        None => {}
                    }
                }
                if branch_bare && !branch_full {
                    if bare.is_none() {
                        bare = Some(dep.name.clone());
                    }
                } else if branch_full {
                    any_full = true;
                }
            }
        }
        if let Some(bare) = bare {
            return MatchClass::BareOnly(bare);
        }
        if any_full {
            return MatchClass::Full;
        }
        MatchClass::Unknown
    }

    /// The atoms of a require string: a plain name yields itself; a
    /// rich `(a or b)` expression yields its requirement atoms,
    /// recursing into parenthesised groups. Segments behind an
    /// `if` / `unless` / `else` keyword are conditions, not
    /// requirements, and end the list at that nesting level.
    fn split_rich_atoms(req_name: &str) -> Vec<String> {
        let mut out = Vec::new();
        Self::split_rich_into(req_name.trim(), &mut out, 0);
        out
    }

    fn split_rich_into(s: &str, out: &mut Vec<String>, nesting: usize) {
        let mut atoms = Vec::new();
        let mut depth = 0i32;
        let mut current = String::new();
        for word in s.split_whitespace() {
            for c in word.chars() {
                match c {
                    '(' => depth += 1,
                    // Clamp at zero: a stray `)` must not push the
                    // depth negative and deaden every following
                    // depth-0 operator (#1177 item 4).
                    ')' => depth = (depth - 1).max(0),
                    _ => {}
                }
            }
            if depth == 0 && matches!(word, "and" | "or" | "with" | "without") {
                atoms.push(std::mem::take(&mut current));
                continue;
            }
            if depth == 0 && matches!(word, "if" | "unless" | "else") {
                // The condition tail belongs to the segment being
                // built; the atoms collected so far (plus this one)
                // are the requirement side.
                break;
            }
            if !current.is_empty() {
                current.push(' ');
            }
            current.push_str(word);
        }
        if !current.trim().is_empty() {
            atoms.push(current);
        }
        for atom in atoms {
            let atom = atom.trim();
            // A fully parenthesised group is a sub-expression: its
            // atoms are the requirements.
            if atom.len() >= 2 && atom.starts_with('(') && atom.ends_with(')') {
                let inner = &atom[1..atom.len() - 1];
                // Only recurse when the opening paren really spans
                // the whole atom (balanced at the last character).
                let mut d = 0i32;
                let mut spans = true;
                for (i, c) in inner.char_indices() {
                    match c {
                        '(' => d += 1,
                        ')' => {
                            d -= 1;
                            if d < 0 && i != inner.len() - 1 {
                                spans = false;
                            }
                        }
                        _ => {}
                    }
                }
                if spans && nesting < crate::pkg::dep::MAX_RICH_DEP_DEPTH {
                    Self::split_rich_into(inner.trim(), out, nesting + 1);
                    continue;
                }
            }
            // Only a leading grouping paren can cling to a leaf
            // atom (a group the splitter did not recurse into); a
            // trailing one is part of the atom itself
            // (`python3.13dist(<name>)`).
            let cleaned = atom.trim_start_matches('(').trim().to_string();
            if !cleaned.is_empty() {
                out.push(cleaned);
            }
        }
    }

    /// Classify one require atom against a requirement's name
    /// variants: `Full` for the name itself, a flavoured
    /// `python<digits>-<name>` (or the dotted `python3.13-<name>`
    /// spelling), or a `python3.Xdist(<name>)` spelling;
    /// `Bare` for the unflavoured `python-<name>` only.
    fn classify_atom(atom: &str, variants: &[String]) -> Option<AtomMatch> {
        // The atom's name token: up to whitespace or a comparison
        // operator (a version tail may follow).
        let name = atom
            .split(|c: char| c.is_whitespace() || "<>=!".contains(c))
            .next()
            .unwrap_or("")
            .trim();
        if name.is_empty() {
            return None;
        }
        // The comparison is PEP 503: `-`, `_` and `.` are the same
        // separator in a distribution name, so a Require on
        // `python3-jaraco.classes` names the declared `jaraco-classes`
        // (the require regex's raw `-`/`_` variants cannot express
        // this; `classify_matches` is the canonical route).
        let in_variants = |n: &str| {
            let cn = pep503(n);
            variants.iter().any(|v| pep503(v) == cn)
        };
        if let Some(inner) = Self::dist_provide_inner(name) {
            return in_variants(inner).then_some(AtomMatch::Full);
        }
        if in_variants(name) {
            return Some(AtomMatch::Full);
        }
        // The flavour prefix matches case-insensitively, like the
        // variant comparison itself (#1177 item 7).
        let rest = name
            .get(.."python".len())
            .filter(|p| p.eq_ignore_ascii_case("python"))
            .map(|_| &name["python".len()..]);
        if let Some(rest) = rest
            && let Some((digits, sub)) = rest.split_once('-')
        {
            if digits.bytes().any(|b| b.is_ascii_digit())
                && digits.bytes().all(|b| b.is_ascii_digit() || b == b'.')
            {
                return in_variants(sub).then_some(AtomMatch::Full);
            }
            if digits.is_empty() {
                return in_variants(sub).then_some(AtomMatch::Bare);
            }
        }
        None
    }

    /// The full capability a require leaf names. Rich-expression
    /// leaves split the name from its qualifier
    /// (`python3.13dist` / `dulwich`), while a plain header leaf
    /// keeps the whole spelling in its name; reconstruct the
    /// `name(qualifier)` form for the split shape so classification
    /// sees the capability it would see in the plain shape.
    fn leaf_capability(leaf: &crate::pkg::dep::DepLeaf) -> String {
        match &leaf.qualifier {
            Some(q) if !leaf.name.contains('(') => format!("{}({})", leaf.name, q),
            _ => leaf.name.clone(),
        }
    }

    /// The Python tree a dist-info directory belongs to: the path
    /// prefix ending at the first `pythonX.Y` or `site-packages`
    /// component, or the directory itself when it has neither (a
    /// dist-info outside any Python tree is its own tree, so only a
    /// same-directory neighbour can credit it).
    fn python_tree_key(dir: &str) -> String {
        let parts: Vec<&str> = dir.split('/').collect();
        for (i, part) in parts.iter().enumerate() {
            let is_version = part.strip_prefix("python").is_some_and(|v| {
                let mut it = v.splitn(2, '.');
                let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
                it.next().is_some_and(digits) && it.next().is_some_and(digits)
            });
            if is_version || *part == "site-packages" {
                return parts[..=i].join("/");
            }
        }
        dir.to_string()
    }

    /// The inner name of a `python3.Xdist(<name>)` capability, if the
    /// string has that shape.
    fn dist_provide_inner(name: &str) -> Option<&str> {
        static DIST_RE: OnceLock<Regex> = OnceLock::new();
        let re = DIST_RE.get_or_init(|| {
            Regex::new(r"(?i)^python\d+(\.\d+)?dist\(([^()]*)\)$").expect("static regex")
        });
        let caps = re.captures(name).ok().flatten()?;
        caps.get(2).map(|m| m.as_str())
    }

    /// The alternative branches of one require entry (#1177
    /// item 9): a plain entry is a single branch holding its
    /// leaves; a rich entry splits at `or` - each alternative is
    /// its own branch, with `and`/`with`/`without` groups combined
    /// into every branch they join and `if`/`unless` contributing
    /// their `then` side. Past the shared rich-depth budget of
    /// branches the entry falls back to one pooled branch of all
    /// its leaves.
    fn require_branches(dep: &crate::pkg::dep::DepInfo) -> Vec<Vec<crate::pkg::dep::DepLeaf>> {
        use crate::pkg::dep::{DepExpr, DepLeaf, MAX_RICH_DEP_DEPTH, parse_dep_expr};

        fn walk(expr: &DepExpr, depth: usize) -> Option<Vec<Vec<DepLeaf>>> {
            if depth > MAX_RICH_DEP_DEPTH {
                return None;
            }
            match expr {
                DepExpr::Simple {
                    name,
                    qualifier,
                    flags,
                    epoch,
                    version,
                    release,
                } => Some(vec![vec![DepLeaf {
                    name: name.clone(),
                    qualifier: qualifier.clone(),
                    flags: *flags,
                    epoch: *epoch,
                    version: version.clone(),
                    release: release.clone(),
                }]]),
                DepExpr::Or(children) => {
                    let mut out = Vec::new();
                    for child in children {
                        out.extend(walk(child, depth + 1)?);
                        if out.len() > MAX_RICH_DEP_DEPTH {
                            return None;
                        }
                    }
                    Some(out)
                }
                DepExpr::And(children) => {
                    let mut acc: Vec<Vec<DepLeaf>> = vec![Vec::new()];
                    for child in children {
                        let branches = walk(child, depth + 1)?;
                        let mut next = Vec::new();
                        for a in &acc {
                            for b in &branches {
                                let mut joined = a.clone();
                                joined.extend(b.iter().cloned());
                                next.push(joined);
                                if next.len() > MAX_RICH_DEP_DEPTH {
                                    return None;
                                }
                            }
                        }
                        acc = next;
                    }
                    Some(acc)
                }
                DepExpr::With { lhs, rhs } | DepExpr::Without { lhs, rhs } => {
                    let lhs_branches = walk(lhs, depth + 1)?;
                    let rhs_branches = walk(rhs, depth + 1)?;
                    let mut out = Vec::new();
                    for a in &lhs_branches {
                        for b in &rhs_branches {
                            let mut joined = a.clone();
                            joined.extend(b.iter().cloned());
                            out.push(joined);
                            if out.len() > MAX_RICH_DEP_DEPTH {
                                return None;
                            }
                        }
                    }
                    Some(out)
                }
                DepExpr::If { then, .. } | DepExpr::Unless { then, .. } => walk(then, depth + 1),
            }
        }

        match parse_dep_expr(&dep.name) {
            DepExpr::Simple { .. } => vec![dep.leaves()],
            expr => walk(&expr, 0).unwrap_or_else(|| vec![dep.leaves()]),
        }
    }

    /// The floor comparison (#1024 §3.3): a kept requirement whose
    /// declared lower bound the matching RPM Requires do not carry.
    /// The verdict is computed per require entry first (#1177
    /// item 9): each `or` branch of a rich entry is judged on its
    /// own leaves — a branch carrying a usable floor is governed by
    /// that floor (a branch mixing floored and unversioned matching
    /// leaves counts as floored), and an entry with an unversioned
    /// branch is an unversioned entry even when a sibling branch
    /// carries a floor, its own floors then not credited. Separate
    /// entries are conjunctive, so the per-entry verdicts join:
    /// the entries' floors join by maximum — a joined floor below
    /// the metadata's fires `python-require-floor-below-metadata`,
    /// a joined floor at or above it is quiet — and only when no
    /// entry carries a floor does an unversioned entry fire
    /// `python-require-unversioned-despite-metadata-floor`. A
    /// requirement no RPM Require names at all is
    /// `python-missing-require`'s finding, not these ones', and a
    /// requirement met by the package's own Provides has no RPM
    /// floor to compare.
    fn check_require_floor(&self, pkg: &Pkg, out: &mut Filter, req: &Requirement) {
        let Some((floor, floor_text)) = Self::metadata_floor(req) else {
            return;
        };
        let mut variants = Self::module_names(&req.name, &req.extras);
        variants.extend(self.stem_variants(&req.name, &req.extras));
        let mut any_match = false;
        let mut any_unversioned_entry = false;
        let mut joined_floor: Option<(Pep440Version, String)> = None;
        for dep in pkg.requires.iter().chain(&pkg.prereq) {
            let mut entry_match = false;
            let mut entry_unversioned = false;
            let mut entry_floor: Option<(Pep440Version, String)> = None;
            for branch in Self::require_branches(dep) {
                let mut branch_match = false;
                let mut branch_unversioned = false;
                let mut branch_highest: Option<(Pep440Version, String)> = None;
                for leaf in &branch {
                    if Self::classify_atom(&Self::leaf_capability(leaf), &variants).is_none() {
                        continue;
                    }
                    branch_match = true;
                    match Self::leaf_floor(leaf) {
                        LeafFloor::Unversioned => branch_unversioned = true,
                        LeafFloor::Versioned => {}
                        LeafFloor::Floor(leaf_floor) => {
                            let floor_str = match leaf.epoch {
                                Some(e) if e > 0 => {
                                    format!("{e}:{}", leaf.version.as_deref().unwrap_or(""))
                                }
                                _ => leaf.version.clone().unwrap_or_default(),
                            };
                            if branch_highest.as_ref().is_none_or(|(h, _)| {
                                leaf_floor.cmp(h) == std::cmp::Ordering::Greater
                            }) {
                                branch_highest = Some((leaf_floor, floor_str));
                            }
                        }
                    }
                }
                if !branch_match {
                    continue;
                }
                entry_match = true;
                match branch_highest {
                    Some((h, h_text)) => {
                        if entry_floor
                            .as_ref()
                            .is_none_or(|(b, _)| h.cmp(b) == std::cmp::Ordering::Greater)
                        {
                            entry_floor = Some((h, h_text));
                        }
                    }
                    None if branch_unversioned => entry_unversioned = true,
                    None => {}
                }
            }
            if !entry_match {
                continue;
            }
            any_match = true;
            if entry_unversioned {
                any_unversioned_entry = true;
            } else if let Some(f) = entry_floor
                && joined_floor
                    .as_ref()
                    .is_none_or(|(b, _)| f.0.cmp(b) == std::cmp::Ordering::Greater)
            {
                joined_floor = Some(f);
            }
        }
        if !any_match {
            return;
        }
        match joined_floor {
            Some((f, h_text)) if f.cmp(&floor) == std::cmp::Ordering::Less => {
                add_info(
                    out,
                    Level::Warning,
                    pkg,
                    "python-require-floor-below-metadata",
                    &[
                        &req.name,
                        "metadata-floor",
                        &floor_text,
                        "rpm-floor",
                        &h_text,
                    ],
                );
            }
            Some(_) => {}
            None if any_unversioned_entry => {
                add_info(
                    out,
                    Level::Warning,
                    pkg,
                    "python-require-unversioned-despite-metadata-floor",
                    &[
                        &req.name,
                        "metadata-floor",
                        &floor_text,
                        "rpm-floor",
                        "unversioned",
                    ],
                );
            }
            None => {}
        }
    }

    /// The strongest lower bound a requirement's specifier declares
    /// (#1024 §3.3): the largest version among its `>=`, `>`, `~=`
    /// and `==` clauses. The bound is the version value alone — a
    /// `> 2.0` clause contributes 2.0, exactly as the issue defines
    /// the comparison — and `!=`-only requirements declare no bound.
    fn metadata_floor(req: &Requirement) -> Option<(Pep440Version, String)> {
        let mut best: Option<(Pep440Version, String)> = None;
        for clause in req.specifier.split(',') {
            let clause = Self::python_strip(clause);
            let Some((op, ver)) = ["===", "==", ">=", "<=", "!=", "~=", ">", "<"]
                .iter()
                .find_map(|op| {
                    clause
                        .strip_prefix(op)
                        .map(|v| (*op, Self::python_strip(v)))
                })
            else {
                continue;
            };
            if !matches!(op, ">=" | ">" | "~=" | "==" | "===") {
                continue;
            }
            let ver = ver.strip_suffix(".*").unwrap_or(ver);
            let Some(v) = pep440_parse(ver) else {
                continue;
            };
            if best
                .as_ref()
                .is_none_or(|(b, _)| v.cmp(b) == std::cmp::Ordering::Greater)
            {
                best = Some((v, ver.to_string()));
            }
        }
        best
    }

    /// The floor state of one RPM require leaf: a `>`/`>=`
    /// constraint, or an exact `=` pin, yields its `Floor`; a
    /// `<`/`<=` constraint bounds from above and yields no floor
    /// but is still `Versioned`, as is a floor-shaped constraint
    /// whose version does not parse. Only a leaf with no version
    /// constraint at all is `Unversioned` (#1177 item 2).
    fn leaf_floor(leaf: &crate::pkg::dep::DepLeaf) -> LeafFloor {
        use crate::pkg::dep::{RPMSENSE_EQUAL, RPMSENSE_GREATER, RPMSENSE_LESS};
        let sense = leaf.flags & (RPMSENSE_LESS | RPMSENSE_GREATER | RPMSENSE_EQUAL);
        if sense == 0 {
            return LeafFloor::Unversioned;
        }
        // `!=` (LESS|GREATER, no EQUAL) imposes neither a floor
        // nor a ceiling: it admits versions on both sides of the
        // point, so it stays merely `Versioned`.
        if sense & RPMSENSE_LESS != 0
            && sense & RPMSENSE_GREATER != 0
            && sense & RPMSENSE_EQUAL == 0
        {
            return LeafFloor::Versioned;
        }
        if sense & RPMSENSE_GREATER == 0
            && !(sense & RPMSENSE_EQUAL != 0 && sense & RPMSENSE_LESS == 0)
        {
            return LeafFloor::Versioned;
        }
        let Some(version) = leaf.version.as_deref() else {
            return LeafFloor::Versioned;
        };
        rpm_to_pep440(version, leaf.epoch).map_or(LeafFloor::Versioned, LeafFloor::Floor)
    }

    /// The ceiling comparison (#1232), the upper-bound mirror of
    /// the floor comparison: a kept requirement whose declared
    /// range the matching RPM Requires cut from above. The verdict
    /// is computed per require entry first, exactly as the floor
    /// verdict is: each `or` branch of a rich entry is judged on
    /// its own leaves — a branch's ceiling is the lowest ceiling
    /// its matching leaves carry (a branch mixing ceilinged and
    /// unversioned matching leaves counts as ceilinged), an entry
    /// with an unversioned branch is an open entry whose own
    /// ceilings are not credited, and so is an entry with a branch
    /// carrying no usable ceiling at all (floor-only or unparsable
    /// leaves): such a branch admits versions above a sibling
    /// branch's ceiling, so crediting that ceiling would claim a
    /// cap the entry does not impose. Separate
    /// entries are conjunctive, so the credited entry ceilings
    /// join by minimum. The finding fires when the joined ceiling
    /// cuts the declared range: below the range's upper end, or —
    /// against an inclusive upper end — exclusive at the same
    /// version, which excludes a version the metadata itself
    /// admits; a metadata range with no upper end is cut by any
    /// RPM ceiling. The finding is informational: an upper bound
    /// the metadata does not declare records a packaging-intent
    /// divergence, not a defect. A requirement no RPM Require
    /// names at all is `python-missing-require`'s finding, not
    /// this one's, and a requirement met by the package's own
    /// Provides has no RPM ceiling to compare.
    fn check_require_ceiling(&self, pkg: &Pkg, out: &mut Filter, req: &Requirement) {
        let meta = Self::metadata_ceiling(req);
        // A declared-but-garbled upper end is not an unbounded range:
        // when the specifier carries an upper clause but none of them
        // parses, there is no usable ceiling to cut against, so the
        // check stays quiet -- as the floor side does when the
        // metadata declares no usable floor -- instead of firing on
        // any RPM ceiling for a range the metadata never left open.
        if meta.is_none() && Self::metadata_ceiling_has_unparsable(req) {
            return;
        }
        let mut variants = Self::module_names(&req.name, &req.extras);
        variants.extend(self.stem_variants(&req.name, &req.extras));
        let mut any_match = false;
        let mut joined_ceiling: Option<CeilingBound> = None;
        for dep in pkg.requires.iter().chain(&pkg.prereq) {
            let mut entry_match = false;
            let mut entry_open = false;
            let mut entry_ceiling: Option<CeilingBound> = None;
            for branch in Self::require_branches(dep) {
                let mut branch_match = false;
                let mut branch_unversioned = false;
                let mut branch_versioned = false;
                let mut branch_lowest: Option<CeilingBound> = None;
                for leaf in &branch {
                    if Self::classify_atom(&Self::leaf_capability(leaf), &variants).is_none() {
                        continue;
                    }
                    branch_match = true;
                    match Self::leaf_ceiling(leaf) {
                        LeafCeiling::Unversioned => branch_unversioned = true,
                        LeafCeiling::Versioned => branch_versioned = true,
                        LeafCeiling::Ceiling(c) => {
                            if branch_lowest
                                .as_ref()
                                .is_none_or(|b| ceiling_cmp(&c, b) == std::cmp::Ordering::Less)
                            {
                                branch_lowest = Some(c);
                            }
                        }
                    }
                }
                if !branch_match {
                    continue;
                }
                entry_match = true;
                match branch_lowest {
                    Some(c) => {
                        if entry_ceiling
                            .as_ref()
                            .is_none_or(|b| ceiling_cmp(&c, b) == std::cmp::Ordering::Greater)
                        {
                            entry_ceiling = Some(c);
                        }
                    }
                    None if branch_unversioned || branch_versioned => entry_open = true,
                    None => {}
                }
            }
            if !entry_match {
                continue;
            }
            any_match = true;
            if !entry_open
                && let Some(c) = entry_ceiling
                && joined_ceiling
                    .as_ref()
                    .is_none_or(|b| ceiling_cmp(&c, b) == std::cmp::Ordering::Less)
            {
                joined_ceiling = Some(c);
            }
        }
        if !any_match {
            return;
        }
        let Some(joined) = joined_ceiling else {
            return;
        };
        let cuts = match &meta {
            None => true,
            Some(m) => ceiling_cmp(&joined, m) == std::cmp::Ordering::Less,
        };
        if cuts {
            let meta_text = match &meta {
                Some(m) => m.text.clone(),
                None => "none".to_string(),
            };
            add_info(
                out,
                Level::Info,
                pkg,
                "python-require-upper-bound-contradicts-metadata",
                &[
                    &req.name,
                    "metadata-ceiling",
                    &meta_text,
                    "rpm-upper-bound",
                    &joined.text,
                ],
            );
        }
    }

    /// Whether the specifier declares an upper clause whose version
    /// does not parse (#1243): the mirror of `metadata_ceiling`'s
    /// clause classification, so a garbled upper end is visible
    /// separately from a genuinely unbounded range. A compatible
    /// release over a single segment parses fine and implies no
    /// ceiling by design, so it is not unparsable here.
    fn metadata_ceiling_has_unparsable(req: &Requirement) -> bool {
        for clause in req.specifier.split(',') {
            let clause = Self::python_strip(clause);
            let Some((op, ver)) = ["===", "==", ">=", "<=", "!=", "~=", ">", "<"]
                .iter()
                .find_map(|op| {
                    clause
                        .strip_prefix(op)
                        .map(|v| (*op, Self::python_strip(v)))
                })
            else {
                continue;
            };
            let unparsable = match op {
                "<" | "<=" | "~=" => pep440_parse(ver).is_none(),
                "==" | "===" => match ver.strip_suffix(".*") {
                    Some(prefix) => pep440_parse(prefix).is_none(),
                    None => pep440_parse(ver).is_none(),
                },
                _ => false,
            };
            if unparsable {
                return true;
            }
        }
        false
    }

    /// The upper end of the range a requirement's specifier
    /// declares (#1232): the most restrictive of its explicit
    /// `<` / `<=` clauses, a bare `==` clause (the range's only
    /// point is its own upper end, admitted), and the exclusive
    /// ceilings a `== v.*` wildcard or a `~= v` compatible-release
    /// clause implies under PEP 440 (the prefix bump: `== 1.2.*`
    /// ends below 1.3, `~= 1.4.5` below 1.5, `~= 1.4` below 2).
    /// `None` when the specifier declares no upper constraint at
    /// all — the range is unbounded above — and clauses whose
    /// version does not parse contribute nothing, as on the floor
    /// side.
    fn metadata_ceiling(req: &Requirement) -> Option<CeilingBound> {
        let mut best: Option<CeilingBound> = None;
        let offer = |c: CeilingBound, best: &mut Option<CeilingBound>| {
            if best
                .as_ref()
                .is_none_or(|b| ceiling_cmp(&c, b) == std::cmp::Ordering::Less)
            {
                *best = Some(c);
            }
        };
        for clause in req.specifier.split(',') {
            let clause = Self::python_strip(clause);
            let Some((op, ver)) = ["===", "==", ">=", "<=", "!=", "~=", ">", "<"]
                .iter()
                .find_map(|op| {
                    clause
                        .strip_prefix(op)
                        .map(|v| (*op, Self::python_strip(v)))
                })
            else {
                continue;
            };
            match op {
                "<" | "<=" => {
                    let Some(v) = pep440_parse(ver) else {
                        continue;
                    };
                    offer(
                        CeilingBound {
                            version: v,
                            inclusive: op == "<=",
                            text: format!("{op} {ver}"),
                        },
                        &mut best,
                    );
                }
                "==" | "===" => {
                    if let Some(prefix) = ver.strip_suffix(".*") {
                        let Some(base) = pep440_parse(prefix) else {
                            continue;
                        };
                        let Some(v) = Self::prefix_bump(&base, false) else {
                            continue;
                        };
                        offer(
                            CeilingBound {
                                version: v,
                                inclusive: false,
                                text: format!("{op} {ver}"),
                            },
                            &mut best,
                        );
                    } else {
                        let Some(v) = pep440_parse(ver) else {
                            continue;
                        };
                        offer(
                            CeilingBound {
                                version: v,
                                inclusive: true,
                                text: format!("{op} {ver}"),
                            },
                            &mut best,
                        );
                    }
                }
                "~=" => {
                    let Some(base) = pep440_parse(ver) else {
                        continue;
                    };
                    let Some(v) = Self::prefix_bump(&base, true) else {
                        continue;
                    };
                    offer(
                        CeilingBound {
                            version: v,
                            inclusive: false,
                            text: format!("{op} {ver}"),
                        },
                        &mut best,
                    );
                }
                _ => {}
            }
        }
        best
    }

    /// The exclusive version a prefix clause ends below. A
    /// wildcard's prefix is the whole version (`== 1.2.*` ends
    /// below `[1, 3]`, `== 1.*` below `[2]`); a compatible-release
    /// clause's prefix drops the last segment (`~= 1.4.5` ends
    /// below `[1, 5]`, `~= 1.4` below `[2]`), and over a single
    /// segment it pins no prefix and implies no ceiling. The
    /// ceiling is the prefix with its last segment incremented; an
    /// increment that overflows degrades to no ceiling.
    /// The epoch carries over; pre/post/dev do not participate in
    /// a prefix. The empty-release guards below are load-bearing:
    /// `Version::new` panics on an empty release.
    fn prefix_bump(base: &Pep440Version, compatible: bool) -> Option<Pep440Version> {
        let rel = base.release();
        let keep = if compatible {
            if rel.len() < 2 {
                return None;
            }
            rel.len() - 1
        } else {
            if rel.is_empty() {
                return None;
            }
            rel.len()
        };
        let mut release: Vec<u64> = rel[..keep].to_vec();
        let last = release.last_mut()?;
        *last = last.checked_add(1)?;
        Some(Pep440Version::new(release).with_epoch(base.epoch()))
    }

    /// The ceiling state of one RPM require leaf, the mirror of
    /// `leaf_floor`: a `<` constraint yields an exclusive ceiling,
    /// a `<=` constraint or an exact `=` pin an inclusive one; a
    /// lower-bound-only constraint yields no ceiling but is still
    /// `Versioned`, as is an upper-bound constraint whose version
    /// does not parse. Only a leaf with no version constraint at
    /// all is `Unversioned`.
    fn leaf_ceiling(leaf: &crate::pkg::dep::DepLeaf) -> LeafCeiling {
        use crate::pkg::dep::{RPMSENSE_EQUAL, RPMSENSE_GREATER, RPMSENSE_LESS};
        let sense = leaf.flags & (RPMSENSE_LESS | RPMSENSE_GREATER | RPMSENSE_EQUAL);
        if sense == 0 {
            return LeafCeiling::Unversioned;
        }
        // `!=` (LESS|GREATER, no EQUAL) imposes neither a floor
        // nor a ceiling: it admits versions on both sides of the
        // point, so it stays merely `Versioned`.
        if sense & RPMSENSE_LESS != 0
            && sense & RPMSENSE_GREATER != 0
            && sense & RPMSENSE_EQUAL == 0
        {
            return LeafCeiling::Versioned;
        }
        let inclusive = if sense & RPMSENSE_LESS != 0 {
            sense & RPMSENSE_EQUAL != 0
        } else if sense & RPMSENSE_EQUAL != 0 && sense & RPMSENSE_GREATER == 0 {
            true
        } else {
            return LeafCeiling::Versioned;
        };
        let Some(version) = leaf.version.as_deref() else {
            return LeafCeiling::Versioned;
        };
        let op = if sense & RPMSENSE_LESS != 0 {
            if inclusive { "<=" } else { "<" }
        } else {
            "="
        };
        let ver_text = match leaf.epoch {
            Some(e) if e > 0 => format!("{e}:{version}"),
            _ => version.to_string(),
        };
        rpm_to_pep440(version, leaf.epoch).map_or(LeafCeiling::Versioned, |v| {
            LeafCeiling::Ceiling(CeilingBound {
                version: v,
                inclusive,
                text: format!("{op} {ver_text}"),
            })
        })
    }

    /// `python-dist-info-version-mismatch` (#1024 §3.2): the version
    /// in the package's own dist-info METADATA disagrees with the RPM
    /// version under PEP 440. The version-0 arm — an own-name
    /// dist-info at 0.0.0 in a non-0 RPM, the metadata never stamped —
    /// fires for any source package; the general arm is scoped to
    /// `python-*` sources. A dist-info that is not the package's own
    /// (its `Name` does not PEP 503-match the package key) never
    /// fires.
    fn check_dist_info_version(&self, pkg: &Pkg, out: &mut Filter, di: &DistInfo) {
        let (Some(dist_name), Some(meta_text)) = (&di.dist_name, &di.metadata_version) else {
            return;
        };
        if pep503(dist_name) != Self::package_key(&pkg.name) {
            return;
        }
        let Some(meta) = pep440_parse(meta_text) else {
            return;
        };
        let rpm_text = pkg.tag_str(Tag::VERSION).unwrap_or_default();
        let Some(rpmv) = rpm_to_pep440(&rpm_text, pkg.tag_i64(Tag::EPOCH)) else {
            return;
        };
        if pep440_is_zero(&meta) {
            if !pep440_is_zero(&rpmv) {
                add_info(
                    out,
                    Level::Warning,
                    pkg,
                    "python-dist-info-version-mismatch",
                    &[dist_name, meta_text, &rpm_text],
                );
            }
            return;
        }
        if !Self::source_is_python(pkg) {
            return;
        }
        if meta.cmp(&rpmv) != std::cmp::Ordering::Equal {
            add_info(
                out,
                Level::Warning,
                pkg,
                "python-dist-info-version-mismatch",
                &[dist_name, meta_text, &rpm_text],
            );
        }
    }

    /// Whether the package's source package is a `python-*` source,
    /// from the `SOURCERPM` header (`python-foo-1.0-1.src.rpm`).
    fn source_is_python(pkg: &Pkg) -> bool {
        let Some(srpm) = pkg.source_rpm.as_deref() else {
            return false;
        };
        let stem = srpm.strip_suffix(".src.rpm").unwrap_or(srpm);
        // Version and release contain no '-': the source name is what
        // precedes the last two dash-separated components.
        let mut parts = stem.rsplitn(3, '-');
        let (Some(_rel), Some(_ver), Some(name)) = (parts.next(), parts.next(), parts.next())
        else {
            return false;
        };
        name == "python"
            || name.starts_with("python3.")
            || Self::python_prefixed_rest(name).is_some()
    }

    /// The dependency name a `python3-foo`-style RPM require stands for,
    /// lowercased; `None` for requires of any other shape.
    fn leftover_dep_name(req: &str) -> Option<String> {
        // The dotted flavour spelling (`python3.13-foo`) is the
        // same shape `classify_atom` handles; `\d*` alone stops
        // at the `.` and would skip it entirely.
        let py_re = PYTHON_NAME_RE.get_or_init(|| {
            Regex::new(r"^python\d*(?:\.\d+)?-(?P<name>.+)$").expect("static regex")
        });
        let caps = py_re.captures(req).ok().flatten()?;
        let module = caps
            .get(1)
            .map(|m| m.as_str().trim().to_lowercase())
            .unwrap_or_default();
        if module.is_empty() {
            None
        } else {
            Some(module)
        }
    }

    /// RPM require strings that no dist-info in `dist_infos` accounts
    /// for (#481a): the declared names are unioned across all of the
    /// package's dist-infos (each evaluated with its own marker
    /// `python_version`), and each require is returned at most once.
    /// Names are compared in PEP 503 canonical form, so a requirement
    /// declared as `jaraco-classes` also accounts for an RPM require
    /// on `python3-jaraco.classes` (the reference compares raw
    /// `-`/`_` variants only and reports that pair).
    /// Extra markers are evaluated, not skipped: the reference runs the
    /// full PEP 508 environment over them.
    fn leftover_require_strings(
        req_names: &[String],
        dist_infos: &[(&[Requirement], &str)],
        stems: &HashMap<String, Vec<String>>,
    ) -> Vec<String> {
        // The reference returns early when a distribution declares no
        // requirements; the union keeps that guard: with nothing
        // declared anywhere, every pythonX-* require would be reported.
        if dist_infos.iter().all(|(reqs, _)| reqs.is_empty()) {
            return Vec::new();
        }
        let mut wanted: Vec<String> = Vec::new();
        for (reqs, python_version) in dist_infos {
            for req in *reqs {
                // An extra-gated requirement counts as declared once
                // its extra is requested: the RPM Require is the
                // packager's statement that the extra is enabled (see
                // `marker_holds_leftover`), so it is not a leftover
                // even though the marker does not hold with no extra
                // requested.
                if let Some(m) = &req.marker
                    && !Self::marker_holds_leftover(m, python_version)
                    && !Self::extra_names_in_marker(m)
                        .iter()
                        .any(|name| Self::marker_holds_leftover_with_extra(m, python_version, name))
                {
                    continue;
                }
                wanted.extend(Self::module_names(&req.name, &req.extras));
                wanted.extend(Self::stem_variants_for(stems, &req.name, &req.extras));
            }
        }
        let wanted: Vec<String> = wanted.iter().map(|n| pep503(n)).collect();
        let mut out: Vec<String> = Vec::new();
        for req in req_names {
            let Some(module) = Self::leftover_dep_name(req) else {
                continue;
            };
            if module == "base" || module == "devel" {
                continue;
            }
            let variants: Vec<String> = Self::module_names(&module, &[])
                .iter()
                .map(|n| pep503(n))
                .collect();
            if !variants.iter().any(|v| wanted.contains(v)) && !out.contains(req) {
                out.push(req.clone());
            }
        }
        out
    }

    /// Whether a leftover candidate is proven used (#481b): the
    /// package's shipped code imports a dotted module path that
    /// either *is* the dependency — the full path PEP 503-normalises
    /// to the dependency's name (`azure.mgmt.network` for
    /// `azure-mgmt-network`), or the path's top-level component does
    /// (`starlette.routing` for `starlette`: a submodule of the
    /// dependency's own module tree) — or is exactly a module path a
    /// provider package's metadata seen in this run attributes to
    /// the dependency (`providers`: module path -> provider keys).
    /// Neither name arm can repeat the shared-namespace confusion: a
    /// namespace top level (`azure`) never equals a namespaced
    /// dependency's name (`azure-mgmt-core`), so importing
    /// `azure.mgmt.network` says nothing about `azure-mgmt-core`,
    /// however many `azure-*` packages are installed. Anything else
    /// keeps firing: the suppression is a proof, not a heuristic.
    fn leftover_suppressed(
        req: &str,
        imports: &HashSet<String>,
        providers: &HashMap<String, HashSet<String>>,
    ) -> bool {
        let Some(dep) = Self::leftover_dep_name(req) else {
            return false;
        };
        let key = pep503(&dep);
        imports.iter().any(|path| {
            pep503(path) == key
                || path.split('.').next().is_some_and(|top| pep503(top) == key)
                || providers.get(path).is_some_and(|keys| keys.contains(&key))
        })
    }

    /// The provider key for a package name: `python313-opencv` and
    /// `python3-opencv` both key as `opencv`; a name without the python
    /// prefix keys as itself. PEP 503 normalised.
    fn package_key(pkg_name: &str) -> String {
        // Strip a leading `python3-` / `python313-` style prefix, if any.
        let stripped = Self::python_prefixed_rest(pkg_name).unwrap_or(pkg_name);
        pep503(stripped)
    }

    /// The part of a `python<digits>-...` name after its python
    /// prefix (`python3-foo` and `python313-foo` both yield
    /// `foo`), or `None` when the name has no such prefix. The
    /// prefix grammar - `python`, digits and dots, a dash - is
    /// the one `package_key` strips (#1177 item 6).
    fn python_prefixed_rest(name: &str) -> Option<&str> {
        let rest = name.strip_prefix("python")?;
        let digits: usize = rest
            .chars()
            .take_while(|c| c.is_ascii_digit() || *c == '.')
            .map(|c| c.len_utf8())
            .sum();
        rest[digits..].strip_prefix('-')
    }

    /// The distribution name of an egg-info directory:
    /// `foo_bar-1.0.egg-info` -> `foo_bar` (the version is the last
    /// `-`-separated component starting with a digit).
    fn egg_info_dist_name(dir: &str) -> Option<String> {
        let base = dir.rsplit('/').next().unwrap_or(dir);
        let stem = base.strip_suffix(".egg-info")?;
        let name = match stem.rfind('-') {
            Some(idx)
                if stem[idx + 1..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_digit()) =>
            {
                &stem[..idx]
            }
            _ => stem,
        };
        if name.is_empty() {
            None
        } else {
            Some(name.to_string())
        }
    }

    /// The module paths a dist-info attests shipping: the exact
    /// dotted paths derived from `RECORD`, plus the names listed in
    /// `top_level.txt`. The two sources are not equivalent:
    /// `top_level.txt` names top levels only, so a name it lists
    /// attests that top level itself and nothing below it — the
    /// `azure` every `azure-*` distribution lists does not attest
    /// `azure.mgmt.network`. `RECORD` carries the full paths, which
    /// is what makes subpackage attribution possible at all.
    fn dist_module_paths(pkg: &Pkg, di: &DistInfo) -> Vec<String> {
        let record = pkg.read_file(&format!("{}/RECORD", di.dir));
        let mut out = Self::module_paths_from_record(&record);
        let top = pkg.read_file(&format!("{}/top_level.txt", di.dir));
        for line in top.lines() {
            let name = line.trim();
            if !name.is_empty() && !out.iter().any(|p| p == name) {
                out.push(name.to_string());
            }
        }
        out
    }

    /// Module paths attested by a dist-info `RECORD`: each entry,
    /// read relative to the site-packages root, contributes the
    /// paths of [`Self::module_paths_for_file`]. Paths escaping the
    /// root (`../..`) are skipped.
    fn module_paths_from_record(record: &str) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for line in record.lines() {
            let path = line.split(',').next().unwrap_or("").trim();
            if path.is_empty() || path.starts_with("..") || path.starts_with('/') {
                continue;
            }
            for module in Self::module_paths_for_file(path) {
                if !out.contains(&module) {
                    out.push(module);
                }
            }
        }
        out
    }

    /// The module paths one shipped file attests, given its path
    /// relative to the site-packages root: the file's own module
    /// path (`a/b.py` -> `a.b`, `a/__init__.py` -> `a`,
    /// `a/b.abi3.so` -> `a.b`) and its containing package directory
    /// (`a/b.py` also attests `a`). A directory is attested only by
    /// a file shipped directly in it, never by a deeper descendant,
    /// so a shared namespace directory is attested by nobody in
    /// particular: `azure/mgmt/core/__init__.py` attests
    /// `azure.mgmt.core`, not `azure` or `azure.mgmt`. Non-code
    /// files attest nothing, and entries under a
    /// `.dist-info`/`.egg-info` directory or `__pycache__` are
    /// skipped.
    fn module_paths_for_file(rel_path: &str) -> Vec<String> {
        let mut parts: Vec<&str> = rel_path.split('/').collect();
        let Some(file) = parts.pop() else {
            return Vec::new();
        };
        if file.is_empty()
            || parts.iter().any(|p| {
                *p == "__pycache__" || p.ends_with(".dist-info") || p.ends_with(".egg-info")
            })
        {
            return Vec::new();
        }
        let dir = parts.join(".");
        let module: Option<String> = if file == "__init__.py" {
            if dir.is_empty() {
                None
            } else {
                Some(dir.clone())
            }
        } else if let Some(stem) = file.strip_suffix(".py") {
            Some(join_module(&dir, stem))
        } else if file.split('.').any(|c| c == "so") {
            let stem = file.split('.').next().unwrap_or("");
            if stem == "__init__" {
                if dir.is_empty() {
                    None
                } else {
                    Some(dir.clone())
                }
            } else {
                Some(join_module(&dir, stem))
            }
        } else {
            None
        };
        let Some(module) = module else {
            return Vec::new();
        };
        if module.is_empty() {
            return Vec::new();
        }
        let mut out = vec![module];
        if !dir.is_empty() && !out.contains(&dir) {
            out.push(dir);
        }
        out
    }

    /// The module paths a package ships under a site-packages
    /// directory, from its file list — the same per-file derivation
    /// `RECORD` entries get ([`Self::module_paths_for_file`]).
    fn site_packages_module_paths(pkg: &Pkg) -> Vec<String> {
        static SITELIB_RE: OnceLock<Regex> = OnceLock::new();
        let sitelib_re = SITELIB_RE.get_or_init(|| {
            Regex::new(&format!("{}/", Self::sitelib_pattern())).expect("static regex")
        });
        let mut out: Vec<String> = Vec::new();
        for pkgfile in &pkg.files {
            if pkg.ghost_files.contains(&pkgfile.name) {
                continue;
            }
            let Some(caps) = sitelib_re.captures(&pkgfile.name).ok().flatten() else {
                continue;
            };
            let whole = caps.get(0).expect("regex match");
            let rest = &pkgfile.name[whole.end()..];
            for module in Self::module_paths_for_file(rest) {
                if !out.contains(&module) {
                    out.push(module);
                }
            }
        }
        out
    }

    /// Whether the package ships any Python code at all: a `.py` or
    /// `.pyc` file, or a compiled extension module (`.so`). A package
    /// with none of these is a metadata-only metapackage (#481c).
    fn package_has_code(pkg: &Pkg) -> bool {
        pkg.files.iter().any(|f| {
            !pkg.ghost_files.contains(&f.name)
                && (f.name.ends_with(".py") || f.name.ends_with(".pyc") || f.name.ends_with(".so"))
        })
    }

    /// Dotted module paths imported by the package's shipped `.py`
    /// files. The scan runs over the code skeleton
    /// ([`strip_strings_and_comments`]): an `import` mentioned in a
    /// docstring, a string literal or a comment is not an import, and
    /// files under `/usr/share/doc` are documentation examples, not
    /// the package's code — neither counts as proof of use. Relative
    /// imports are the package's own modules and are skipped, and
    /// dynamic imports (`importlib`, `__import__`) are not chased — a
    /// dependency used only that way is unprovable and keeps firing.
    fn scan_imports(pkg: &Pkg) -> HashSet<String> {
        let mut out = HashSet::new();
        for pkgfile in &pkg.files {
            if !pkgfile.name.ends_with(".py")
                || pkg.ghost_files.contains(&pkgfile.name)
                || pkgfile.name.starts_with("/usr/share/doc/")
            {
                continue;
            }
            let content = pkg.read_file(&pkgfile.name);
            let code = strip_strings_and_comments(&content);
            // A parenthesised `from` import spans lines; join the
            // lines while parens are open so the submodule names
            // on continuation lines are recorded too. String and
            // comment parens are already blanked above, so a raw
            // paren count is safe here.
            let mut logical = String::new();
            let mut depth: i32 = 0;
            for line in code.lines() {
                if depth > 0 {
                    logical.push(' ');
                }
                logical.push_str(line);
                depth += line.chars().filter(|c| *c == '(').count() as i32
                    - line.chars().filter(|c| *c == ')').count() as i32;
                if depth <= 0 {
                    depth = 0;
                    Self::scan_import_line(&logical, &mut out);
                    logical.clear();
                }
            }
            if !logical.is_empty() {
                Self::scan_import_line(&logical, &mut out);
            }
        }
        out
    }

    /// The remainder after an `import`/`from` verb plus following
    /// whitespace -- any whitespace, not just a space, since
    /// Python allows tabs after the verb. `None` when the verb
    /// is not followed by whitespace, so `importfoo` is no import.
    fn strip_import_verb<'a>(line: &'a str, verb: &str) -> Option<&'a str> {
        let rest = line.strip_prefix(verb)?;
        let rest = rest.strip_prefix(|c: char| c.is_whitespace())?;
        Some(rest.trim_start())
    }

    /// Split `rest` at a whitespace-delimited `import` keyword:
    /// (module part, names part), both trimmed. `None` when there
    /// is no such keyword (the `import` inside `importlib` or
    /// `foo.import` is not one).
    fn split_import_keyword(rest: &str) -> Option<(&str, &str)> {
        for (idx, _) in rest.match_indices("import") {
            let before_ok = rest[..idx]
                .chars()
                .last()
                .is_some_and(|c| c.is_whitespace());
            let after = &rest[idx + "import".len()..];
            let after_ok =
                after.is_empty() || after.chars().next().is_some_and(|c| c.is_whitespace());
            if before_ok && after_ok {
                return Some((rest[..idx].trim_end(), after.trim_start()));
            }
        }
        None
    }

    fn scan_import_line(line: &str, out: &mut HashSet<String>) {
        let line = line.trim_start();
        if let Some(rest) = Self::strip_import_verb(line, "import") {
            // `import a.b, c as d`
            for part in rest.split(',') {
                let dotted = part.split_whitespace().next().unwrap_or("");
                Self::push_module_path(dotted, out);
            }
        } else if let Some(rest) = Self::strip_import_verb(line, "from") {
            // `from a.b import c, d as e`: the statement imports `a.b`
            // and each named submodule (`a.b.c`), so record both —
            // `from azure.mgmt import network` proves
            // `azure.mgmt.network`, not the shared `azure` namespace.
            let (dotted, names) = match Self::split_import_keyword(rest) {
                Some((d, n)) => (d, Some(n)),
                None => (rest.trim(), None),
            };
            if dotted.starts_with('.') {
                return;
            }
            if Self::push_module_path(dotted, out)
                && let Some(names) = names
            {
                for part in names.split(',') {
                    let name = part
                        .trim()
                        .trim_matches(|c| c == '(' || c == ')')
                        .split_whitespace()
                        .next()
                        .unwrap_or("");
                    if Self::is_module_component(name) {
                        Self::push_module_path(&format!("{dotted}.{name}"), out);
                    }
                }
            }
        }
    }

    /// Record `dotted` when it is a well-formed dotted module path
    /// (every component an identifier); returns whether it was.
    fn push_module_path(dotted: &str, out: &mut HashSet<String>) -> bool {
        if !dotted.is_empty() && dotted.split('.').all(Self::is_module_component) {
            out.insert(dotted.to_string());
            true
        } else {
            false
        }
    }

    fn is_module_component(part: &str) -> bool {
        !part.is_empty()
            && part
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && part.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    }
}

/// Join a package directory path and a module stem into a dotted
/// module path (`("a.b", "c")` -> `"a.b.c"`; `("", "c")` -> `"c"`).
fn join_module(dir: &str, stem: &str) -> String {
    if dir.is_empty() {
        stem.to_string()
    } else {
        format!("{dir}.{stem}")
    }
}

/// Blank out string literals and comments in Python source,
/// preserving newlines — and therefore line numbers and line
/// starts — so line-based scanning sees only the code skeleton. A
/// backslash pair never terminates a literal (true for raw strings
/// too: a closing quote cannot follow an odd number of backslashes),
/// which is the only escape rule the scan needs. F-string
/// expressions stay blanked with the rest of the literal: an
/// `import` statement cannot appear inside one.
fn strip_strings_and_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c == '#' {
            // Comment: dropped up to (not including) the newline.
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c != '"' && c != '\'' {
            out.push(c);
            i += 1;
            continue;
        }
        // String literal: blank it whole, opening quotes included.
        let triple = i + 2 < chars.len() && chars[i + 1] == c && chars[i + 2] == c;
        let opening = if triple { 3 } else { 1 };
        for _ in 0..opening {
            out.push(' ');
        }
        i += opening;
        while i < chars.len() {
            let ch = chars[i];
            if ch == '\\' && i + 1 < chars.len() {
                out.push(' ');
                out.push(if chars[i + 1] == '\n' { '\n' } else { ' ' });
                i += 2;
                continue;
            }
            if triple {
                if ch == c && i + 2 < chars.len() && chars[i + 1] == c && chars[i + 2] == c {
                    out.push(' ');
                    out.push(' ');
                    out.push(' ');
                    i += 3;
                    break;
                }
            } else if ch == c {
                out.push(' ');
                i += 1;
                break;
            } else if ch == '\n' {
                // Unterminated single-line literal: it ends here.
                break;
            }
            out.push(if ch == '\n' { '\n' } else { ' ' });
            i += 1;
        }
    }
    out
}

/// PEP 503 name normalisation: lowercase, with runs of `-`, `_` and `.`
/// collapsed to a single `-`.
fn pep503(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for c in name.chars() {
        if c == '-' || c == '_' || c == '.' {
            if !out.is_empty() && !out.ends_with('-') {
                out.push('-');
            }
        } else {
            out.push(c.to_ascii_lowercase());
        }
    }
    while out.ends_with('-') {
        out.pop();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn e3_classify_atom_splits_version_tail() {
        assert!(matches!(
            PythonCheck::classify_atom("python3-foo>=1.0", &["python3-foo".to_string()]),
            Some(AtomMatch::Full)
        ));
        assert!(PythonCheck::classify_atom("python3-foo", &["other".to_string()]).is_none());
    }

    #[test]
    fn e3_require_branches_caps_cartesian_blowup() {
        use crate::pkg::dep::DepInfo;
        let left = (1..=10)
            .map(|i| format!("a{i}"))
            .collect::<Vec<_>>()
            .join(" or ");
        let mid = (1..=6)
            .map(|i| format!("b{i}"))
            .collect::<Vec<_>>()
            .join(" or ");
        let right = (1..=10)
            .map(|i| format!("c{i}"))
            .collect::<Vec<_>>()
            .join(" or ");
        let dep = DepInfo {
            name: format!("(({left}) and ({mid})) or ({right})"),
            flags: 0,
            epoch: None,
            version: None,
            release: None,
        };
        let out = PythonCheck::require_branches(&dep);
        assert_eq!(out.len(), 1, "capped walk falls back to leaves: {out:?}");
    }

    #[test]
    fn e3_leaf_floor_grades_bounds() {
        use crate::pkg::dep::{DepLeaf, RPMSENSE_GREATER, RPMSENSE_LESS};
        let leaf = |flags: u32| DepLeaf {
            name: "x".to_string(),
            qualifier: None,
            flags,
            epoch: None,
            version: Some("1.0".to_string()),
            release: None,
        };
        assert!(matches!(
            PythonCheck::leaf_floor(&leaf(RPMSENSE_GREATER)),
            LeafFloor::Floor(_)
        ));
        assert!(matches!(
            PythonCheck::leaf_floor(&leaf(RPMSENSE_LESS)),
            LeafFloor::Versioned
        ));
    }

    #[test]
    fn e3_strip_strings_and_comments_keeps_continuation_newline() {
        let out = strip_strings_and_comments("'a\\\nB'");
        assert!(out.contains('\n'), "continuation newline lost: {out:?}");
    }

    #[test]
    fn e3_malformed_marker_needs_balance() {
        assert_eq!(PythonCheck::eval_marker_expr_opt("((", "3.12", ""), None);
        assert_eq!(PythonCheck::eval_marker_expr_opt("(x)", "3.12", ""), None);
        assert_eq!(
            PythonCheck::eval_marker_expr_opt("(sys_platform == 'linux')", "3.12", ""),
            Some(true)
        );
    }

    #[test]
    fn e3_marker_non_holding_comparisons_fail() {
        assert!(!PythonCheck::marker_atom_holds(
            "python_version <= \"3.10\"",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "python_version != \"3.12\"",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "python_version <= \"3.12\"",
            "3.12",
            ""
        ));
    }

    #[test]
    fn marker_malformed_version_fails_closed() {
        // `3.` is not a PEP 440 version: the old segment splitter
        // compared it as `3`, so `python_version > "3."` held on
        // 3.12. A malformed marker version is a definite false for
        // every operator except `!=` (see
        // `marker_invalid_specifier_falls_back_to_string_operators`:
        // `packaging` falls back to string inequality there, so
        // `!= "3."` and `!= "3.x"` hold).
        for atom in [
            "python_version == \"3.\"",
            "python_version < \"3.\"",
            "python_version <= \"3.\"",
            "python_version > \"3.\"",
            "python_version >= \"3.\"",
        ] {
            assert!(
                !PythonCheck::marker_atom_holds(atom, "3.12", ""),
                "{atom} must fail closed"
            );
        }
        // The complete quoted operand reaches PEP 440 in both orders:
        // a non-version fails closed, a pre-release compares as one.
        // (`!= "3.x"` is the string-fallback exception above.)
        for atom in [
            "python_version == \"3.x\"",
            "\"3.x\" == python_version",
            "\"3.x\" != python_version",
            "python_version >= \"3.13a1\"",
            "\"3.13a1\" <= python_version",
        ] {
            assert!(
                !PythonCheck::marker_atom_holds(atom, "3.12", ""),
                "{atom} must fail closed"
            );
        }
        // A well-formed pre-release compares, not fails closed.
        assert!(PythonCheck::marker_atom_holds(
            "python_version < \"3.13a1\"",
            "3.12",
            ""
        ));
        // An unquoted operand is not a PEP 508 comparison at all:
        // fail closed rather than falling through to holding.
        assert!(!PythonCheck::marker_atom_holds(
            "python_version == 3.12",
            "3.12",
            ""
        ));
        // Well-formed versions still compare.
        assert!(PythonCheck::marker_atom_holds(
            "python_version > \"3.10\"",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "python_version > \"3.12\"",
            "3.12",
            ""
        ));
    }

    #[test]
    fn marker_not_propagates_invalidity() {
        // Unary `not` is rejected outright (plusky CR 6399014876
        // comment 6): PEP 508 has no unary `not`, and `packaging`
        // rejects the whole requirement as InvalidRequirement there
        // — so every `not ...` form below is invalid, including a
        // genuinely false comparison, which no longer negates to
        // true. Malformed expressions still fail closed before any
        // negation could apply: the atoms below stay invalid
        // (`None`) — an unquoted operand, and `~=` with an invalid
        // specifier (`~=` has no `_operators` entry, so `packaging`
        // raises UndefinedComparison).
        for marker in [
            "not python_version == 3.12",
            "not python_version ~= '3.10.*'",
            "not python_version < \"3.9\"",
            "not(python_version == '3.11')",
            "not (python_version == '3.11')",
        ] {
            assert!(
                !PythonCheck::eval_marker_expr(marker, "3.12", ""),
                "{marker} must be rejected, not negated"
            );
        }
        // Invalidity propagates through `and`/`or` as well.
        assert!(!PythonCheck::eval_marker_expr(
            "python_version >= \"3.9\" and not python_version ~= '3.10.*'",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::eval_marker_expr(
            "python_version < \"3.9\" or python_version == 3.12",
            "3.12",
            ""
        ));
    }

    #[test]
    fn marker_plusky_five_inline_cases() {
        // plusky CR 6392750065: the five inline cases, in order,
        // against Python `packaging` on 3.12 (packaging 26.3,
        // python_version pinned to 3.12). The probe failed on
        // b7b2d431 as [false, false, false, true, true].
        let cases = [
            "python_version == '3.*'",
            "python_version != '2.*'",
            "python_version ~= '3.10'",
            "not python_version == 3.12",
            "python_version >= '3.9' or python_version == 3.12",
        ];
        let got: Vec<bool> = cases
            .iter()
            .map(|m| PythonCheck::marker_holds(m, "3.12"))
            .collect();
        assert_eq!(got, vec![true, true, true, false, false]);
    }

    #[test]
    fn marker_plusky_cr_6399014876_eight_cases() {
        // plusky CR 6399014876: five missed + three spurious
        // `python-missing-require` findings, reproduced with
        // `Requires-Dist: w6marker; <marker>` and only python3-other
        // provided, against packaging 26.3 on Linux with
        // python_version=3.12. The five missed are comments 1, 3
        // (two shapes: the bare `in'3.12'` and the suppressed true
        // branch in the `or`), 4 and 5; the three spurious are
        // comment 2 (two `_` operands) and comment 6 (unary `not`).
        // All rows probed against `packaging.markers` 26.3.
        // The `<` rows on invalid specifiers are false there,
        // not a string comparison: `packaging`'s `_operators`
        // table maps `<` / `>` to always-false (probed at env
        // 3.12 and 3.13), so plusky's "both evaluate false" is
        // exactly what the reference does - there is no
        // string-fallback tension here.
        for (marker, holds) in [
            ("python_version == '3.* '", true),
            ("python_version in'3.12'", true),
            ("sys_platform == 'linux' or python_version in'3.10'", true),
            ("'3.12'in python_version", true),
            ("python_version == '3.12' or sys_platform < 'win32'", true),
            // Spurious (comments 2, 6).
            ("python_version == '3_12'", false),
            ("python_version < '3.12_1'", false),
            ("not(python_version == '3.11')", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6399014876_siblings() {
        // Sibling shapes around CR 6399014876, same shared-layer
        // fixes, all probed against `packaging.markers` 26.3
        // (python_version pinned to 3.12) except the `< '3_12'`
        // row, which follows the definite-false convention noted
        // in `marker_plusky_cr_6399014876_eight_cases`.
        for (marker, holds) in [
            // Whitespace around the wildcard (comment 1).
            ("python_version == ' 3.*'", true),
            ("python_version == '3.*  '", true),
            ("python_version == '3.12 '", true),
            ("python_version != '3.* '", false),
            // `in` / `not in` at the operator boundary (comments 3, 4).
            ("python_version in '3.12'", true),
            ("'3.12' in python_version", true),
            ("'3.12' not in python_version", false),
            ("python_version not in'3.12'", false),
            ("python_version not in '3.12'", false),
            ("'3.12'not in python_version", false),
            ("sys_platform == 'linux' and python_version in'3.12'", true),
            (
                "python_version not in'3.12' or sys_platform == 'linux'",
                true,
            ),
            ("'linux' in sys_platform", true),
            ("sys_platform not in 'win32'", true),
            ("sys_platform not in'win32'", true),
            ("'win32' not in sys_platform", true),
            // String ordering operators, forward and reversed:
            // `packaging`'s `_operators` table maps `<` / `>` to
            // always-false and `<=` / `>=` to string equality —
            // never lexicographic ordering. The `or` rows still hold or
            // fail on their left side alone.
            ("sys_platform < 'win32'", false),
            ("sys_platform > 'darwin'", false),
            ("sys_platform <= 'linux'", true),
            ("sys_platform >= 'linux'", true),
            ("sys_platform <= 'win32'", false),
            ("sys_platform >= 'aarch64'", false),
            ("'win32' > sys_platform", false),
            ("'a' < sys_platform", false),
            ("'linux' <= sys_platform", true),
            ("'win32' >= sys_platform", false),
            ("os_name < 'posixx'", false),
            ("platform_machine >= 'x86_64'", true),
            ("implementation_name < 'd'", false),
            ("platform_python_implementation > 'CPyth'", false),
            ("python_version == '3.11' or sys_platform < 'win32'", false),
            ("python_version == '3.*' or sys_platform < 'win32'", true),
            // `===` on a string var is undefined in `packaging`
            // (UndefinedComparison), so it stays invalid.
            ("sys_platform === 'linux'", false),
            // Forward `===` strips surrounding whitespace (OCR LOW
            // on 01a6ed77); the reversed form compares the quoted
            // candidate as-is.
            ("python_version === '3.12 '", true),
            ("python_version === ' 3.12'", true),
            ("'3.12 ' === python_version", false),
            // Whitespace INSIDE a forward `===` operand makes the
            // specifier invalid: the atom is
            // invalid, so it must not join an `or` branch that
            // holds. The reversed form compares the candidate
            // as-is, so its whitespace rows stay definite false.
            ("python_version === '3. 12'", false),
            ("python_version === 'a b'", false),
            ("'3. 12' === python_version", false),
            // `_` operands, every shape (comment 2).
            ("python_version == '3_12 '", false),
            ("python_version == '3.12_1'", false),
            ("python_version == '3.12_0'", false),
            ("python_version == '3_12.*'", false),
            ("python_version != '3_12.*'", true),
            ("python_version ~= '3_10'", false),
            ("\"3_12\" == python_version", false),
            ("\"3.12_1\" == python_version", false),
            ("\"3_12\" != python_version", false),
            ("\"3_10\" ~= python_version", false),
            ("python_version == '3.12+foo_1'", false),
            // `<` on an invalid specifier is false per
            // `packaging`'s `_operators` table (always-false),
            // not a string comparison - see the note in
            // `marker_plusky_cr_6399014876_eight_cases`.
            ("python_version < '3_12'", false),
            // Unary `not` is rejected in every form (comment 6).
            ("not python_version == '3.11'", false),
            ("not (python_version == '3.11')", false),
            ("not sys_platform == 'linux'", false),
            (
                "python_version == '3.12' or not sys_platform == 'linux'",
                false,
            ),
            (
                "python_version == '3.12' and not (sys_platform == 'linux')",
                false,
            ),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
        // `extra` ordering goes through the atom evaluator, not
        // `marker_holds` (which skips any marker mentioning `extra`
        // for the missing-require path). Same `_operators` table:
        // `<` is always false, `>=` is string equality.
        assert!(!PythonCheck::eval_marker_expr("extra < 'zzz'", "3.12", ""));
        assert!(!PythonCheck::eval_marker_expr("extra <= 'zzz'", "3.12", ""));
        assert!(PythonCheck::eval_marker_expr("extra >= ''", "3.12", ""));
        // Strict validity matches `packaging` on every shape,
        // including `_` in local segments.
        for (v, valid) in [
            ("3.12", true),
            ("3_12", false),
            ("3.12_1", false),
            ("3.12+foo", true),
            ("3.12+foo_1", true),
            ("3.12+foo.1", true),
            ("3.12+foo+bar", false),
            ("3.12_0", false),
            ("3.12a1", true),
            ("3.*", false),
            ("garbage", false),
            ("", false),
        ] {
            assert_eq!(
                pep440_parse_strict(v).is_some(),
                valid,
                "pep440_parse_strict({v})"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6399014876_or_compositions() {
        // `or` / `and` propagate invalidity (`?` in
        // `eval_marker_expr_opt`), so an atom that is invalid in
        // `packaging` must stay invalid here and an atom that is a
        // definite false must stay definite - both directions are
        // pinned at composition level, not just as single atoms.
        // All rows probed against `packaging.markers` 26.3.
        for (marker, env, holds) in [
            // Forward `===` with internal whitespace is invalid,
            // so the holding right side
            // does not rescue the expression.
            (
                "python_version === '3. 12' or python_version == '3.12'",
                "3.12",
                false,
            ),
            (
                "python_version === 'a b' or python_version == '3.12'",
                "3.12",
                false,
            ),
            // Reversed `===` with whitespace is a definite false,
            // so the holding right side does rescue it.
            (
                "'3. 12' === python_version or python_version == '3.12'",
                "3.12",
                true,
            ),
            // Reversed `~=` with an unparsable candidate is a
            // definite false (`contains` coerces in 26.3), and
            // forward `~=` with an unparsable env likewise - neither
            // poisons the holding branch.
            (
                "\"3_10\" ~= python_version or python_version == '3.12'",
                "3.12",
                true,
            ),
            (
                "python_version ~= '3.10' or sys_platform == 'linux'",
                "3.12+foo+bar",
                true,
            ),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "marker: {marker} (env {env})"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6400524969_cases() {
        // plusky CR 6400524969: four spurious and two missed
        // `python-missing-require` findings, reproduced with
        // `Requires-Dist: w6marker; <marker>` and only python3-other
        // provided, against packaging 26.3 on Linux with
        // python_version=3.12. All rows probed against
        // `packaging.markers` 26.3.
        for (marker, holds) in [
            // Missed (comments 1, 4).
            ("python_version != '3.12 .*'", true),
            (
                "python_version == '3.12' or python_version == python_version",
                true,
            ),
            // Spurious (comments 1, 2, 3) and the sys.platform
            // follow-up.
            ("python_version == '3 .*'", false),
            ("python_version == '3.12 .*'", false),
            ("python_version == \"3.12'x\"", false),
            ("sys_platform == \"linux's\"", false),
            ("sys.platform == 'win32'", false),
            // Controls: the trailing-space wildcard still holds, and
            // the alias holds for its own value.
            ("python_version == '3.* '", true),
            ("python_version == '3.12.*'", true),
            ("sys.platform == 'linux'", true),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6400524969_siblings() {
        // Sibling shapes around CR 6400524969, same shared-layer
        // fixes: quote capture through the matching delimiter (also
        // the reversed and `in` forms), whole-wildcard validation,
        // legacy variable aliases, and variable-vs-variable
        // comparisons. All rows probed against `packaging.markers`
        // 26.3 (python_version pinned to 3.12) except the
        // `platform.version` row, which the port fails closed per
        // the ledgered policy for `platform_version` — the alias
        // routes to the same bucket as the canonical name.
        for (marker, holds) in [
            // Quote capture, reversed forms (comments 2, 3).
            ("\"3.12'x\" == python_version", false),
            ("\"3.12'x\" in python_version", false),
            ("python_version in \"3.12'x\"", true),
            ("sys_platform == 'linux\"s'", false),
            ("'linux\"s' == sys_platform", false),
            // Whole-wildcard validation (comment 1): internal
            // whitespace anywhere in the operand defeats the prefix
            // match; a trailing space after `.*` does not.
            ("python_version == '3.12 .* '", false),
            ("python_version == '3 .12.*'", false),
            ("python_version != '3 .*'", true),
            ("python_version == '3.12.* '", true),
            // Legacy aliases (follow-up): `packaging`'s parser
            // replaces `.` with `_` in variable names.
            ("os.name == 'posix'", true),
            ("os.name == 'nt'", false),
            ("platform.machine == 'x86_64'", true),
            ("platform.machine == 'aarch64'", false),
            ("python_implementation == 'CPython'", true),
            ("python_implementation == 'PyPy'", false),
            ("platform.python_implementation == 'CPython'", true),
            ("platform.version == 'x'", false),
            // Variable-vs-variable (comment 4): `packaging`
            // resolves only the left-hand variable and takes the
            // right-hand variable's NAME as the literal, so these
            // are definite values, not invalid — and `~=` / `===`
            // on a non-version key stay invalid.
            ("python_version == python_version", false),
            ("python_version != python_version", true),
            ("python_version < python_version", false),
            ("python_version <= python_version", false),
            ("python_version === python_version", false),
            ("python_version ~= python_version", false),
            ("sys_platform == sys_platform", false),
            ("sys_platform != sys_platform", true),
            ("sys_platform <= sys_platform", false),
            ("sys_platform in sys_platform", false),
            ("python_version in python_version", false),
            ("python_version not in python_version", true),
            ("os_name == os_name", false),
            ("python_version == sys_platform", false),
            ("python_version > sys_platform", false),
            ("python_version >= sys_platform", false),
            ("sys_platform > python_version", false),
            // Compositions: the definite right branch no longer
            // poisons the holding branch either way.
            (
                "python_version == '3.12' and python_version == python_version",
                false,
            ),
            (
                "python_version == python_version or sys_platform == 'linux'",
                true,
            ),
            // An unquoted literal stays invalid — the variable
            // path is for recognized variables only.
            ("python_version == 3.12", false),
            ("python_version == foo", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
        // `extra` rows go through `eval_marker_expr`: `marker_holds`
        // short-circuits any marker mentioning `extra` (an optional
        // dependency is skipped there by design), so the atom
        // evaluator never sees them through that entry point.
        for (marker, holds) in [
            ("extra == extra", false),
            ("extra != extra", true),
            ("extra in extra", true),
            ("extra not in extra", false),
        ] {
            assert_eq!(
                PythonCheck::eval_marker_expr(marker, "3.12", ""),
                holds,
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6400524969_extra_names() {
        // The extra-name extractor truncates at the other quote too
        // (same pattern as comments 2-3): `extra == "a'b"` must
        // yield the full name, not `a`.
        assert_eq!(
            PythonCheck::extra_names_in_marker("extra == \"a'b\""),
            vec!["a'b".to_string()]
        );
        assert_eq!(
            PythonCheck::extra_names_in_marker("'a\"b' == extra"),
            vec!["a\"b".to_string()]
        );
        assert_eq!(
            PythonCheck::extra_names_in_marker("extra == 'client'"),
            vec!["client".to_string()]
        );
    }

    #[test]
    fn marker_plusky_cr_6400524969_emission() {
        // plusky CR 6400524969, emission level: `Requires-Dist:
        // w6marker; <marker>` with only python3-other provided.
        // The two missed markers hold, so their absence fires; the
        // five spurious ones do not hold, so nothing fires.
        let config = Config::default();
        for marker in [
            "python_version != '3.12 .*'",
            "python_version == '3.12' or python_version == python_version",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert_eq!(findings.len(), 1, "marker {marker}: {findings:?}");
            assert_eq!(findings[0].0, "python-missing-require");
        }
        for marker in [
            "python_version == '3 .*'",
            "python_version == '3.12 .*'",
            "python_version == \"3.12'x\"",
            "sys_platform == \"linux's\"",
            "sys.platform == 'win32'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert!(findings.is_empty(), "marker {marker}: {findings:?}");
        }
    }

    #[test]
    fn marker_plusky_cr_6401833728_cases() {
        // plusky CR 6401833728: two missed and two spurious
        // `python-missing-require` findings, reproduced with
        // `Requires-Dist: w6marker; <marker>` and only python3-other
        // provided, against packaging 26.0 on Linux with
        // python_version=3.12. All rows probed against
        // `packaging.markers` 26.3 (26.0 and 26.3 agree on these
        // markers).
        for (marker, holds) in [
            // Missed (comment 1): the unevaluated left-hand
            // variable is false, not invalid, so the holding
            // sibling counts.
            (
                "python_version == '3.12' or python_full_version == python_version",
                true,
            ),
            (
                "python_version == '3.12' or platform_release == sys_platform",
                true,
            ),
            // Spurious (comment 2): a misspelled variable is not
            // an environment key — `packaging` rejects the marker
            // outright.
            ("python_verison == '3.9'", false),
            ("sys_platfrom == 'win32'", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
        // Invalidity, not mere falsity: an invalid atom poisons
        // the whole `or` — a holding sibling must not rescue it.
        for marker in [
            "python_version == '3.12' or python_verison == '3.9'",
            "python_version == '3.12' or sys_platfrom == 'win32'",
            "python_version == '3.12' or foo == 'platform_release'",
        ] {
            assert!(
                !PythonCheck::marker_holds(marker, "3.12"),
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6401833728_siblings() {
        // Sibling shapes around CR 6401833728, same shared-layer
        // fixes: unevaluated left-hand variables in var==var
        // comparisons, and unrecognized bare names. All rows probed
        // against `packaging.markers` 26.3 (python_version pinned to
        // 3.12), except the `!=` / `not in` rows, which the port
        // fails closed per the ledgered policy for unevaluated keys
        // (`packaging` evaluates the real value there).
        for (marker, holds) in [
            // Unevaluated LHS, other keys (comment 1).
            (
                "python_version == '3.12' or implementation_version == python_version",
                true,
            ),
            (
                "python_version == '3.12' or platform_version == sys_platform",
                true,
            ),
            ("python_full_version == python_version", false),
            ("platform_release == sys_platform", false),
            ("implementation_version == python_version", false),
            ("platform_version == sys_platform", false),
            // `~=` with a variable-name operand is
            // UndefinedComparison in `packaging` — it stays invalid,
            // not false, even beside a holding sibling.
            ("python_full_version ~= python_version", false),
            ("platform_release ~= sys_platform", false),
            (
                "python_version == '3.12' or python_full_version ~= python_version",
                false,
            ),
            // `===` with an unevaluated LHS is a definite false
            // (the value is version-like in the real environment).
            ("python_full_version === python_version", false),
            // `!=` / `not in` with an unevaluated LHS: `packaging`
            // evaluates the real value (true here); the port fails
            // closed per the ledgered unevaluated-keys policy.
            ("python_full_version != python_version", false),
            ("python_full_version not in python_version", false),
            // Unrecognized bare names (comment 2): misspellings of
            // every shape, a case-mismatched key, and a wholly
            // unknown name — all invalid, never holding.
            ("python_versoin == '3.9'", false),
            ("python_versionn == '3.9'", false),
            ("sys_platformd == 'win32'", false),
            ("PYTHON_VERSION == '3.12'", false),
            ("foo == 'platform_release'", false),
            ("foo == 'bar'", false),
            // An unrecognized name stays invalid even beside an
            // unevaluated key — the fail-closed `false` for the known
            // key must not mask it.
            ("python_full_version == foo", false),
            ("foo == python_full_version", false),
            (
                "python_version == '3.12' or python_full_version == foo",
                false,
            ),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6401833728_emission() {
        // plusky CR 6401833728, emission level: `Requires-Dist:
        // w6marker; <marker>` with only python3-other provided.
        // The two missed markers hold, so their absence fires; the
        // two spurious ones are invalid, so nothing fires.
        let config = Config::default();
        for marker in [
            "python_version == '3.12' or python_full_version == python_version",
            "python_version == '3.12' or platform_release == sys_platform",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert_eq!(findings.len(), 1, "marker {marker}: {findings:?}");
            assert_eq!(findings[0].0, "python-missing-require");
        }
        for marker in ["python_verison == '3.9'", "sys_platfrom == 'win32'"] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert!(findings.is_empty(), "marker {marker}: {findings:?}");
        }
    }

    #[test]
    fn marker_plusky_cr_6403297782_cases() {
        // plusky CR 6403297782: three missed and five spurious
        // `python-missing-require` warnings, reproduced with
        // `Requires-Dist: w6marker; <marker>` and only python3-other
        // provided, against packaging 26.0 on Linux with
        // python_version=3.12. All rows probed against
        // `packaging.markers` 26.3 (26.0 and 26.3 agree on these
        // markers).
        for (marker, holds) in [
            // Missed (comment 1): `packaging` resolves a quoted
            // right-hand side naming an environment key as the key.
            ("'linux' == 'sys_platform'", true),
            ("'darwin' == 'sys_platform'", false),
            ("'linux' != 'sys_platform'", false),
            ("'foo' == 'sys_platform'", false),
            ("'3.12' == 'python_version'", true),
            ("'3.1' in 'python_version'", true),
            ("'lin' in 'sys_platform'", true),
            (
                "python_version == '3.12' or 'darwin' == 'sys_platform'",
                true,
            ),
            (
                "python_version == '3.12' or '3.12' == 'python_version'",
                true,
            ),
            // Spurious (comments 2-4): invalid comparisons must
            // not hold, even beside a holding sibling.
            ("python_version === 'bad;value'", false),
            ("python_version === 'bad)'", false),
            ("python_full_version ~= 'bad'", false),
            (
                "python_version == '3.12' or python_version === 'bad;value'",
                false,
            ),
            (
                "python_version == '3.12' or python_version === 'bad)'",
                false,
            ),
            (
                "python_version == '3.12' or python_full_version ~= 'bad'",
                false,
            ),
            ("true", false),
            ("false", false),
            ("python_version == '3.12' or false", false),
            ("python_version == '3.12' or true", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
        // Invalidity, not mere falsity: an invalid atom poisons the
        // whole expression — a holding sibling must not rescue it.
        // Asserted at the tri-state level so a definite false cannot
        // stand in for an invalid comparison.
        for marker in [
            "'linux' == 'nosuchkey'",
            "python_version === 'bad;value'",
            "python_version === 'bad)'",
            "python_full_version ~= 'bad'",
        ] {
            assert_eq!(
                PythonCheck::marker_atom_holds_opt(marker, "3.12", ""),
                None,
                "marker: {marker}"
            );
        }
        for marker in [
            "python_version == '3.12' or python_version === 'bad;value'",
            "python_version == '3.12' or python_version === 'bad)'",
            "python_version == '3.12' or python_full_version ~= 'bad'",
            "true",
            "false",
            "python_version == '3.12' or false",
            "python_version == '3.12' or true",
            "python_version == '3.12' and false",
        ] {
            assert_eq!(
                PythonCheck::eval_marker_expr_opt(marker, "3.12", ""),
                None,
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6403297782_siblings() {
        // Sibling shapes around CR 6403297782: quoted right-hand
        // sides naming other keys, reversed `===` (which needs no
        // gate — the specifier is built from the environment value),
        // `===` / `~=` on string keys (UndefinedComparison in
        // `packaging`), and the fail-closed boundary for unevaluated
        // keys. All rows probed against `packaging.markers` 26.3
        // (python_version pinned to 3.12), except the unevaluated-key
        // rows, which the port fails closed per the ledgered policy
        // (`packaging` evaluates the real value there).
        for (marker, holds) in [
            // Quoted RHS naming other evaluated keys.
            ("'x86_64' == 'platform_machine'", true),
            ("'Linux' == 'platform_system'", true),
            ("'posix' == 'os_name'", true),
            ("'CPython' == 'platform_python_implementation'", true),
            ("'cpython' == 'implementation_name'", true),
            // Quoted RHS naming a key on the left is invalid: the
            // right-hand string is the key position, and 'linux' is
            // not a key.
            ("'sys_platform' == 'linux'", false),
            // A quoted RHS that is not a key is invalid.
            ("'linux' == 'nosuchkey'", false),
            // Reversed `===` needs no gate: the specifier is built
            // from the environment value, so a forbidden delimiter
            // in the candidate is a definite false.
            ("'3.12' === python_version", true),
            ("'bad;value' === python_version", false),
            ("'bad)' === python_version", false),
            // `===` / `~=` on a string key are UndefinedComparison
            // in `packaging` — invalid, never holding.
            ("sys_platform === 'linux'", false),
            ("sys_platform ~= 'linux'", false),
            // Unevaluated keys, quoted RHS: a valid operand fails
            // closed (false), an invalid one stays invalid — pinned
            // at the tri-state level below.
            ("python_full_version === 'foo'", false),
            ("python_full_version ~= '3.10'", false),
            ("'3.10' ~= python_full_version", false),
            ("platform_release ~= 'bad'", false),
            ("platform_release === 'bad)'", false),
            // Fail-closed boundary (ledgered divergence):
            // `packaging` evaluates the real value (true here); the
            // port fails closed on unevaluated keys.
            ("'6.0.0' == 'platform_release'", false),
            ("'3.12.0' == 'python_full_version'", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
        // Tri-state: the invalid `~=` / `===` operands stay invalid
        // for unevaluated keys, and a valid operand fails closed.
        for marker in ["platform_release ~= 'bad'", "platform_release === 'bad)'"] {
            assert_eq!(
                PythonCheck::marker_atom_holds_opt(marker, "3.12", ""),
                None,
                "marker: {marker}"
            );
        }
        assert_eq!(
            PythonCheck::marker_atom_holds_opt("python_full_version === 'foo'", "3.12", ""),
            Some(false),
            "python_full_version === 'foo'"
        );
        assert_eq!(
            PythonCheck::marker_atom_holds_opt("python_full_version ~= '3.10'", "3.12", ""),
            Some(false),
            "python_full_version ~= '3.10'"
        );
        // `extra` rows are asserted at atom level: `marker_holds`
        // skips any marker mentioning `extra` (optional dependency),
        // so it returns false for these without evaluating them.
        assert_eq!(
            PythonCheck::marker_atom_holds_opt("'' == 'extra'", "3.12", ""),
            Some(true),
            "'' == 'extra'"
        );
        assert_eq!(
            PythonCheck::marker_atom_holds_opt("'x' == 'extra'", "3.12", ""),
            Some(false),
            "'x' == 'extra'"
        );
        assert_eq!(
            PythonCheck::marker_atom_holds_opt("extra === ''", "3.12", ""),
            None,
            "extra === ''"
        );
    }

    #[test]
    fn marker_plusky_cr_6403297782_emission() {
        // plusky CR 6403297782, emission level: `Requires-Dist:
        // w6marker; <marker>` with only python3-other provided.
        // The three missed markers hold, so their absence fires;
        // the five spurious ones are invalid, so nothing fires.
        let config = Config::default();
        for marker in [
            "'linux' == 'sys_platform'",
            "python_version == '3.12' or 'darwin' == 'sys_platform'",
            "python_version == '3.12' or '3.12' == 'python_version'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert_eq!(findings.len(), 1, "marker {marker}: {findings:?}");
            assert_eq!(findings[0].0, "python-missing-require");
        }
        for marker in [
            "python_version == '3.12' or python_version === 'bad;value'",
            "python_version == '3.12' or python_version === 'bad)'",
            "python_version == '3.12' or python_full_version ~= 'bad'",
            "true",
            "python_version == '3.12' or false",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert!(findings.is_empty(), "marker {marker}: {findings:?}");
        }
    }

    #[test]
    fn marker_plusky_cr_6404293800_cases() {
        // plusky CR 6404293800: `platform_version` is a string key
        // in `packaging` (not in `MARKERS_REQUIRING_VERSION`), so
        // `~=` / `===` are UndefinedComparison for it in either
        // direction — a valid-looking version operand does not make
        // them defined. The invalid atom must poison the whole
        // expression, not fail closed beside a holding sibling.
        // `platform_release` / `python_full_version` are version
        // keys: the same operators are defined there, so the
        // fail-closed `false` lets the holding sibling count.
        // All rows probed against `packaging.markers` 26.3
        // (python_version pinned to 3.12).
        for (marker, holds) in [
            (
                "python_version == '3.12' or platform_version ~= '3.12'",
                false,
            ),
            (
                "python_version == '3.12' or platform_version === '3.12'",
                false,
            ),
            (
                "python_version == '3.12' or '3.12' ~= platform_version",
                false,
            ),
            (
                "python_version == '3.12' or '3.12' === 'platform_version'",
                false,
            ),
            // Valid controls: version keys accept `~=`.
            (
                "python_version == '3.12' or platform_release ~= '3.12'",
                true,
            ),
            (
                "python_version == '3.12' or python_full_version ~= '3.12'",
                true,
            ),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
        // Invalidity, not mere falsity, in every direction/form:
        // forward, reversed, quoted-key, var==var, and the legacy
        // `platform.version` spelling. The evaluated string keys
        // already reject these operators; pin one as a control.
        for marker in [
            "platform_version ~= '3.12'",
            "platform_version === '3.12'",
            "'3.12' ~= platform_version",
            "'3.12' === platform_version",
            "'3.12' ~= 'platform_version'",
            "'3.12' === 'platform_version'",
            "platform_version === sys_platform",
            "platform_version ~= sys_platform",
            "platform.version ~= '3.12'",
            "platform_version ~= \"3.12\"",
            "\"3.12\" === \"platform_version\"",
            "sys_platform === 'linux'",
            "'linux' === 'sys_platform'",
            "sys_platform === extra",
            // Both sides unevaluated: var==var `~=` is always
            // invalid (the right-hand name is not a version
            // specifier) and `===` is invalid on the string key —
            // the invalidity is terminal, it must not fall through
            // to the fail-closed loop keyed on whichever unevaluated
            // name is mentioned first.
            "platform_version === platform_release",
            "platform_version ~= platform_release",
            "platform_release ~= python_full_version",
            "implementation_version ~= platform_version",
            "python_full_version ~= python_full_version",
            "platform_version === implementation_version",
            "platform.version === platform_release",
            "platform.version ~= platform_release",
        ] {
            assert_eq!(
                PythonCheck::marker_atom_holds_opt(marker, "3.12", ""),
                None,
                "marker: {marker}"
            );
        }
        // Version keys fail closed on a valid `~=` / `===`
        // comparison against an unevaluated value: definite
        // `false`, never invalid.
        for marker in [
            "platform_release ~= '3.12'",
            "python_full_version ~= '3.12'",
            "implementation_version ~= '3.12'",
            "implementation_version === '3.12'",
            "platform_release === '3.12'",
            "'3.12' ~= implementation_version",
            "'3.12' === 'implementation_version'",
            // `===` with a version-key left-hand side is a valid
            // arbitrary-equality specifier over the right-hand name.
            "platform_release === platform_version",
            "python_full_version === platform_version",
            "implementation_version === platform_version",
            // Other operators stay defined for the string key.
            "platform_version == 'x'",
            "'x' in platform_version",
        ] {
            assert_eq!(
                PythonCheck::marker_atom_holds_opt(marker, "3.12", ""),
                Some(false),
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6404293800_emission() {
        // plusky CR 6404293800, emission level: `Requires-Dist:
        // w6marker; <marker>` with only python3-other provided.
        // The four invalid `platform_version` markers fire nothing;
        // the two valid version-key controls hold via the true
        // sibling, so their absence fires — counts [0,0,0,0,1,1].
        let config = Config::default();
        for marker in [
            "python_version == '3.12' or platform_version ~= '3.12'",
            "python_version == '3.12' or platform_version === '3.12'",
            "python_version == '3.12' or '3.12' ~= platform_version",
            "python_version == '3.12' or '3.12' === 'platform_version'",
            // Both-unevaluated var==var siblings of the same class.
            "python_version == '3.12' or platform_version === platform_release",
            "python_version == '3.12' or platform_release ~= python_full_version",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert!(findings.is_empty(), "marker {marker}: {findings:?}");
        }
        for marker in [
            "python_version == '3.12' or platform_release ~= '3.12'",
            "python_version == '3.12' or python_full_version ~= '3.12'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert_eq!(findings.len(), 1, "marker {marker}: {findings:?}");
            assert_eq!(findings[0].0, "python-missing-require");
        }
    }

    #[test]
    fn marker_plusky_cr_6405197909_cases() {
        // plusky CR 6405197909 comment 1: `in` / `not` are operators,
        // not operands. The token filter dropped them even in operand
        // positions, so beside an unevaluated key the atom failed
        // closed (`Some(false)`) instead of invalid, and a holding
        // `or` sibling emitted a spurious warning. Both operand
        // captures are validated independently of the operator;
        // quoted `'in'` / `'not'` stay valid values.
        // Comment 2: quoted captures were compared as raw source.
        // `packaging` decodes the quoted string with Python literal
        // semantics (`ast.literal_eval`) before comparing, so
        // `'3.\x312'` is `3.12`; a malformed escape invalidates the
        // whole marker. All rows probed against `packaging.markers`
        // 26.3 (python_version pinned to 3.12, Linux).
        for (marker, holds) in [
            // The three keyword-operand cases: invalid, so the
            // holding sibling does not rescue the marker.
            (
                "python_version == '3.12' or python_full_version ==not",
                false,
            ),
            (
                "python_version == '3.12' or python_full_version ==in",
                false,
            ),
            ("python_version == '3.12' or in==platform_version", false),
            // The three escape cases, both directions.
            ("python_version == '3.\\x312'", true),
            ("sys_platform == 'lin\\x75x'", true),
            ("python_version != '3.\\x312'", false),
            // A malformed escape beside an unevaluated key poisons
            // the `or` the same way.
            (
                "python_version == '3.12' or python_full_version == '3.\\xzz'",
                false,
            ),
            // Decoding happens before quoted-key resolution, in
            // every reversed form.
            ("'linux' == 'sys_platfor\\x6d'", true),
            ("'3.12' == 'python_versio\\x6e'", true),
            ("'3.1' in 'python_versio\\x6e'", true),
            ("'posix' == 'os_nam\\x65'", true),
            // An escaped `extra` still mentions `extra`: the
            // reference skips on `'extra' in str(req.marker)`, and
            // packaging renders the marker decoded, so the skip
            // check must decode too — the atom itself holds
            // (`extra` is `""`), only the skip suppresses it.
            ("'' == '\\x65xtra'", false),
            ("'' == 'extr\\x61'", false),
            ("sys_platform != '\\x65xtra'", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                holds,
                "marker: {marker}"
            );
        }
        // Keyword operands are invalid in every position and form:
        // glued or spaced, beside evaluated, unevaluated and `extra`
        // keys, `and` / `or` included.
        for marker in [
            "python_full_version ==not",
            "python_full_version ==in",
            "in==platform_version",
            "python_full_version == not",
            "python_full_version == in",
            "not == platform_version",
            "in == platform_version",
            "python_full_version ==\tnot",
            "python_version==not",
            "sys_platform==in",
            "extra ==not",
            "python_full_version ==and",
            "and==platform_version",
            "python_full_version ==or",
            "not in 'x'",
            "in in 'linux'",
        ] {
            assert_eq!(
                PythonCheck::marker_atom_holds_opt(marker, "3.12", ""),
                None,
                "marker: {marker}"
            );
        }
        // Malformed escapes are invalid in every position: forward,
        // reversed, quoted-key, beside an unevaluated key, and with
        // no key at all. A decoded `;` in a `===` operand is invalid
        // the same way a raw one is.
        for marker in [
            "sys_platform == 'lin\\xzzx'",
            "'lin\\xzzx' == sys_platform",
            "'lin\\xzzx' == 'sys_platform'",
            "python_full_version == '3.\\xzz'",
            "'a\\xzz' == 'b'",
            "extra == 'te\\xzz'",
            "sys_platform == 'linux\\'",
            "sys_platform == 'lin\\x7x'",
            "sys_platform == '\\u75'",
            "python_version === 'bad\\x3bvalue'",
        ] {
            assert_eq!(
                PythonCheck::marker_atom_holds_opt(marker, "3.12", ""),
                None,
                "marker: {marker}"
            );
        }
        // Quoted keywords are values, and supported escapes decode
        // exactly once before comparison.
        for (marker, holds) in [
            ("sys_platform == 'in'", false),
            ("'in' == sys_platform", false),
            ("sys_platform != 'not'", true),
            ("extra == 'in'", false),
            ("sys_platform == 'lin\\x75x'", true),
            // Decode once: `\\x75` is a literal backslash plus
            // `x75`, not `u`.
            ("sys_platform == 'lin\\\\x75x'", false),
            // Unknown escapes stay literal, backslash included.
            ("sys_platform == 'lin\\qux'", false),
            ("sys_platform != 'lin\\qux'", true),
            // Octal, unicode and named escapes decode too; the
            // named lookup is case-insensitive.
            ("sys_platform == 'lin\\165x'", true),
            ("sys_platform == 'lin\\u0075x'", true),
            ("sys_platform == 'lin\\U00000075x'", true),
            ("sys_platform == 'lin\\N{LATIN SMALL LETTER U}x'", true),
            ("sys_platform == 'lin\\N{latin small letter u}x'", true),
            // Control escapes decode to the control character.
            ("sys_platform == 'lin\\nux'", false),
            ("sys_platform != 'lin\\nux'", true),
            // An escaped quote of the other kind decodes.
            ("sys_platform == \"lin\\'ux\"", false),
            ("sys_platform == 'lin\\\"ux'", false),
            // Decoding applies to every quoted-operand path:
            // `~=`, `===`, `in`, the unevaluated fail-closed loop
            // and the quoted-key fallthrough.
            ("python_version ~= '3\\x2e10'", true),
            ("python_version === '3\\x2e12'", true),
            ("python_version in '3\\x2e12'", true),
            ("'3\\x2e1' in python_version", true),
            ("platform_version == '\\x23'", false),
            ("'x' == 'platform_versio\\x6e'", false),
        ] {
            assert_eq!(
                PythonCheck::marker_atom_holds_opt(marker, "3.12", ""),
                Some(holds),
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_plusky_cr_6405197909_emission() {
        // plusky CR 6405197909, emission level: `Requires-Dist:
        // w6marker; <marker>` with only python3-other provided.
        // The three keyword-operand markers are invalid and fire
        // nothing; the two decoded comparisons hold and fire; the
        // decoded `!=` does not hold and fires nothing — counts
        // [0,0,0,1,1,0].
        let config = Config::default();
        for marker in [
            "python_version == '3.12' or python_full_version ==not",
            "python_version == '3.12' or python_full_version ==in",
            "python_version == '3.12' or in==platform_version",
            "python_version != '3.\\x312'",
            // Siblings of the same classes.
            "python_version == '3.12' or sys_platform ==not",
            "python_version == '3.12' or python_full_version == '3.\\xzz'",
            // Escaped `extra` mentions: skipped like the plain
            // spelling, in key and value position alike.
            "'' == '\\x65xtra'",
            "sys_platform != '\\x65xtra'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert!(findings.is_empty(), "marker {marker}: {findings:?}");
        }
        for marker in [
            "python_version == '3.\\x312'",
            "sys_platform == 'lin\\x75x'",
            "'linux' == 'sys_platfor\\x6d'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert_eq!(findings.len(), 1, "marker {marker}: {findings:?}");
            assert_eq!(findings[0].0, "python-missing-require");
        }
    }

    #[test]
    fn marker_plusky_cr_6406395138_emission() {
        // plusky CR 6406395138, emission level: `Requires-Dist:
        // w6marker; <marker>` with only python3-other provided.
        // Keyword operators fused to a following word and
        // Unicode whitespace between tokens are invalid and fire
        // nothing; the valid controls hold and fire.
        let config = Config::default();
        for marker in [
            "sys_platform not inpython_version",
            "python_version not insys_platform",
            "python_version == '3.12' or sys_platform not inplatform_version",
            "python_version\u{a0}== '3.12'",
            "python_version == '3.12' or python_version\u{a0}== 'x'",
            // Siblings of the same classes.
            "sys_platform inpython_version",
            "sys_platform == 'linux' andpython_version == '3.12'",
            "python_version\u{2003}== '3.12'",
            "sys_platform not\u{3000}in 'win32'",
            // Unicode whitespace at the marker edges is not
            // trimmed away before evaluation.
            "\u{a0}python_version == '3.12'",
            "python_version == '3.12'\u{a0}",
            // A literal NUL inside a quoted string is invalid.
            "sys_platform != 'lin\0ux'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert!(findings.is_empty(), "marker {marker:?}: {findings:?}");
        }
        for marker in [
            "sys_platform not in'win32'",
            "sys_platform not in sys_platform",
            "python_version\t== '3.12'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert_eq!(findings.len(), 1, "marker {marker:?}: {findings:?}");
            assert_eq!(findings[0].0, "python-missing-require");
        }
        // The leftover path sees the same edges: an extra-gated
        // marker with Unicode whitespace at its edge does not
        // count as declared.
        assert!(!PythonCheck::marker_holds_leftover_with_extra(
            "\u{a0}extra == 'test'",
            "3.12",
            "test"
        ));
        assert!(!PythonCheck::marker_holds_leftover_with_extra(
            "extra == 'test'\u{a0}",
            "3.12",
            "test"
        ));
        // Detection trims Unicode whitespace where the
        // reference does: requires.txt sections and comments,
        // and the METADATA blank-line terminator.
        for (content, is_metadata) in [
            ("[extra]\u{a0}\nw6marker\n", false),
            ("\u{a0}[extra]\nw6marker\n", false),
            ("\u{a0}# comment\n", false),
            (
                "Metadata-Version: 2.1\n\u{a0}\nRequires-Dist: w6marker\n",
                true,
            ),
        ] {
            let reqs = PythonCheck::parse_requirements(content, is_metadata, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert!(findings.is_empty(), "content {content:?}: {findings:?}");
        }
    }

    #[test]
    fn marker_differential_corpus() {
        // Grammar-derived differential corpus against packaging
        // 26.3 (scripts/generate-marker-corpus.py): every key,
        // operator, operand orientation/form, malformed shape,
        // escape form and boolean shape in the generator, plus the
        // named plusky cases from rounds -5 through -9. The only
        // deliberate divergence is the unevaluated-key policy,
        // enumerated per row in the fixture.
        let corpus = include_str!("../../tests/data/marker-corpus.tsv");
        let mut rows = 0usize;
        let mut mismatches: Vec<String> = Vec::new();
        let mut mismatch_counts: HashMap<String, usize> = HashMap::new();
        for line in corpus.lines().filter(|line| !line.starts_with("#")) {
            let fields: Vec<&str> = line.splitn(6, "\t").collect();
            assert_eq!(fields.len(), 6, "corpus line: {line}");
            let (label, class, oracle, expected, divergence, marker_json) = (
                fields[0], fields[1], fields[2], fields[3], fields[4], fields[5],
            );
            assert!(
                divergence == "-" || divergence == "unevaluated-key",
                "corpus line: {line}"
            );
            if divergence == "unevaluated-key" {
                assert_eq!((oracle, expected), ("true", "false"), "corpus line: {line}");
            }
            let marker: String = serde_json::from_str(marker_json)
                .unwrap_or_else(|err| panic!("corpus marker {marker_json}: {err}"));
            let expected = match expected {
                "true" => Some(true),
                "false" => Some(false),
                "invalid" => None,
                other => panic!("corpus expected {other}: {line}"),
            };
            let actual = PythonCheck::eval_marker_expr_opt(&marker, "3.12", "");
            rows += 1;
            if actual != expected {
                *mismatch_counts
                    .entry(format!("{class} {expected:?}->{actual:?}"))
                    .or_default() += 1;
                if mismatches.len() < 50 {
                    mismatches.push(format!(
                        "{label} {class}: oracle={oracle} expected={expected:?} actual={actual:?} marker={marker:?}"
                    ));
                }
            }
        }
        assert!(rows > 20_000, "corpus rows: {rows}");
        let mut counts: Vec<_> = mismatch_counts.into_iter().collect();
        counts.sort();
        assert!(
            mismatches.is_empty(),
            "marker corpus mismatches by class: {counts:?}\n{}",
            mismatches.join("\n")
        );
    }

    #[test]
    fn marker_extra_names_compare_canonicalised() {
        // Extra names canonicalise on both sides of the
        // comparison, as in `packaging`: case and `-`/`_`/`.`
        // runs do not distinguish extras.
        for marker in [
            "extra == 'test-name'",
            "extra == 'Test_Name'",
            "'test.name' == extra",
            "'test-name' == 'extra'",
        ] {
            assert_eq!(
                PythonCheck::eval_marker_expr_opt(marker, "3.12", "Test_Name"),
                Some(true),
                "marker: {marker}"
            );
            assert_eq!(
                PythonCheck::eval_marker_expr_opt(marker, "3.12", "other"),
                Some(false),
                "marker: {marker}"
            );
        }
        // The quoted-key form and a variable name on the other
        // side are not canonicalised, matching `packaging`.
        assert_eq!(
            PythonCheck::eval_marker_expr_opt("'Test_Name' == 'extra'", "3.12", "Test_Name"),
            Some(false)
        );
        assert_eq!(
            PythonCheck::eval_marker_expr_opt("extra == sys_platform", "3.12", "sys_platform"),
            Some(false)
        );
        // Lowercasing is context-sensitive: Greek final sigma
        // canonicalises as in `packaging`, not per character.
        assert_eq!(
            PythonCheck::eval_marker_expr_opt("extra == 'ος'", "3.12", "ΟΣ"),
            Some(true)
        );
        assert_eq!(
            PythonCheck::eval_marker_expr_opt("extra == 'σσ'", "3.12", "ΣΣ"),
            Some(false)
        );
        // `.` is case-ignorable for final sigma where `-`/`_`
        // are not, so lowercasing precedes separator collapse.
        assert_eq!(
            PythonCheck::eval_marker_expr_opt("extra == 'οσ-α'", "3.12", "ΟΣ.Α"),
            Some(true)
        );
        assert_eq!(
            PythonCheck::eval_marker_expr_opt("extra == 'ος-α'", "3.12", "ΟΣ.Α"),
            Some(false)
        );
        assert_eq!(
            PythonCheck::extra_names_in_marker("extra == 'Test_Name'"),
            vec!["Test_Name".to_string()]
        );
        assert!(PythonCheck::marker_holds_leftover_with_extra(
            "extra == 'test-name'",
            "3.12",
            "Test_Name"
        ));
    }

    #[test]
    fn marker_string_escape_decoding() {
        // The decoder contract behind plusky CR 6405197909
        // comment 2, probed against `packaging` 26.3
        // (`ast.literal_eval` over the quoted token).
        // No backslash: borrowed, untouched.
        assert!(matches!(
            decode_marker_string("linux"),
            Some(Cow::Borrowed("linux"))
        ));
        for (raw, decoded) in [
            (r"lin\x75x", "linux"),
            (r"lin\\x75x", r"lin\x75x"),
            (r"lin\qux", r"lin\qux"),
            // Uppercase escape letters are unknown escapes.
            (r"\X41", r"\X41"),
            (r"lin\165x", "linux"),
            (r"\08", "\u{0}8"),
            (r"\777", "\u{1ff}"),
            (r"a\nb\tc", "a\nb\tc"),
            ("a\\\nb", "ab"),
            ("a\\\r\nb", "ab"),
            (r"\N{LATIN SMALL LETTER U}", "u"),
            (r"\N{latin small letter u}", "u"),
            // Name aliases resolve too, as in Python.
            (r"\N{NULL}", "\u{0}"),
            (r"\N{BEL}", "\u{7}"),
            (r"\N{BYTE ORDER MARK}", "\u{feff}"),
            // Lone surrogate: U+FFFD residue (a Rust `String`
            // cannot hold the Python value).
            (r"\ud800", "\u{fffd}"),
        ] {
            assert_eq!(
                decode_marker_string(raw).as_deref(),
                Some(decoded),
                "raw: {raw:?}"
            );
        }
        for raw in [
            r"lin\xzzx",
            r"lin\x7x",
            r"\u75",
            r"\U000075",
            r"\U00110000",
            r"\N{BOGUS NAME}",
            r"\N",
            r"\N{}",
            r"\N{ABC",
            "linux\\",
        ] {
            assert_eq!(decode_marker_string(raw), None, "raw: {raw:?}");
        }
    }

    #[test]
    fn marker_specifier_prefix_matching() {
        // plusky CR 6392750065 comment 1: `==` / `!=` with a `.*`
        // operand are PEP 440 prefix matches, evaluated with the
        // operator and operand together — not standalone-version
        // comparisons. Expected values verified against
        // `packaging.markers` (26.3, python_version pinned to 3.12).
        for (marker, expected) in [
            ("python_version == '3.*'", true),
            ("python_version != '2.*'", true),
            ("python_version == '2.*'", false),
            ("python_version != '3.*'", false),
            ("python_version == '3.12.*'", true),
            ("python_version == '3.1.*'", false),
            ("python_version != '3.1.*'", true),
            // Zero-padded: `3.12` is `3.12.0` under PEP 440.
            ("python_version == '3.12.0.*'", true),
            // A `.*` alone is not a prefix: `packaging` falls back
            // to the string operators, so `==` is false and `!=` is
            // true (see
            // `marker_invalid_specifier_falls_back_to_string_operators`).
            ("python_version == '.*'", false),
            ("python_version != '.*'", true),
            // An ordering operator with a `.*` operand is not a valid
            // specifier: it fails closed (`packaging` 26.3 agrees).
            ("python_version > '3.*'", false),
            ("python_version < '3.*'", false),
            ("python_version >= '3.*'", false),
            ("python_version <= '3.*'", false),
            // A pre-release prefix is not a prefix specifier.
            ("python_version == '3.13a.*'", false),
            // Reversed prefix operands never parse as versions.
            ("\"3.*\" == python_version", false),
            ("\"2.*\" != python_version", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                expected,
                "marker: {marker}"
            );
        }
        // OCR pass 5, finding 3: a prefix match requires the same
        // epoch — `== '1!3.*'` holds at env `1!3.12` and fails at
        // env `3.12`. All rows probed against packaging 26.3.
        for (marker, env, holds) in [
            ("python_version == '1!3.*'", "1!3.12", true),
            ("python_version == '1!3.12.*'", "1!3.12", true),
            ("python_version != '1!3.*'", "1!3.12", false),
            ("python_version != '1!3.12.*'", "1!3.12", false),
            ("python_version == '1!3.*'", "3.12", false),
            ("python_version != '1!3.*'", "3.12", true),
            ("python_version == '3.*'", "1!3.12", false),
            ("python_version != '3.*'", "1!3.12", true),
            ("python_version == '0!3.*'", "1!3.12", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_compatible_release() {
        // plusky CR 6392750065 comment 2: `~=` is evaluated before
        // the fail-closed fallback — `~= '3.10'` is `>= 3.10, == 3.*`.
        // Both the matching case and the upper bound are pinned.
        for (marker, expected) in [
            ("python_version ~= '3.10'", true),
            ("python_version ~= '3.9'", true),
            ("python_version ~= '3.12'", true),
            ("python_version ~= '3.13'", false),
            ("python_version ~= '4.0'", false),
            ("python_version ~= '3.12.1'", false),
            ("python_version ~= '3.10.2'", false),
            ("python_version ~= '2.7'", false),
            // A single-segment operand is not a valid `~=` specifier.
            ("python_version ~= '3'", false),
            // A `.*` operand never parses as a version.
            ("python_version ~= '3.12.*'", false),
            // Reversed: the specifier is built from the environment.
            ("\"3.12\" ~= python_version", true),
            ("\"3.13\" ~= python_version", true),
            ("\"3.10\" ~= python_version", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                expected,
                "marker: {marker}"
            );
        }
        // The upper bound is on the version, not the marker:
        // `~= '3.10'` stops holding at 4.0 but holds at 3.15.
        assert!(!PythonCheck::marker_holds(
            "python_version ~= '3.10'",
            "4.0"
        ));
        assert!(PythonCheck::marker_holds(
            "python_version ~= '3.10'",
            "3.15"
        ));
        // OCR pass 5, finding 2: the compatible release is
        // `>= operand, == <prefix>.*`, and the prefix match requires
        // the same epoch — `~= '3.10'` does not contain `1!3.12`.
        // All rows probed against packaging 26.3.
        for (marker, env, holds) in [
            ("python_version ~= '3.10'", "1!3.12", false),
            ("python_version ~= '3.12'", "1!3.12", false),
            ("python_version ~= '1!3.10'", "1!3.12", true),
            ("\"1!3.12\" ~= python_version", "3.12", false),
            ("\"1!3.10\" ~= python_version", "3.12", false),
            ("\"3.12.post1\" ~= python_version", "3.12", true),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_triple_equals_is_raw_string_equality() {
        // `===` is a PEP 440 specifier operator too: arbitrary
        // equality with no normalisation (`3.12` is not `3.12.0` as
        // a string, though `==` equates them as versions).
        for (marker, expected) in [
            ("python_version === '3.12'", true),
            ("python_version === '3.13'", false),
            ("python_version === '3.12.0'", false),
            ("\"3.12\" === python_version", true),
            ("\"3.13\" === python_version", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, "3.12"),
                expected,
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_unquoted_operand_is_invalid_not_false() {
        // plusky CR 6392750065 comment 3: an unquoted version is
        // invalid, not a definite false — invalidity propagates
        // through `or` instead of joining a fail-closed `false`
        // into holding, and a leading `not` is itself invalid (no
        // unary `not` in PEP 508; plusky CR 6399014876 comment 6).
        // Expected values verified against `packaging.markers`
        // (26.3): both markers raise InvalidMarker there.
        assert!(!PythonCheck::marker_holds(
            "not python_version == 3.12",
            "3.12"
        ));
        assert!(!PythonCheck::marker_holds(
            "python_version >= '3.9' or python_version == 3.12",
            "3.12"
        ));
        // The true-left `or` case: a holding left side must not
        // rescue an invalid right side.
        assert!(!PythonCheck::eval_marker_expr(
            "python_version >= '3.9' or python_version == 3.12",
            "3.12",
            ""
        ));
        // The same invalidity at the atom level, every operator shape.
        for atom in [
            "python_version == 3.12",
            "python_version != 3.12",
            "python_version < 3.12",
            "python_version >= 3.12",
            "python_version in 3.12",
            "python_version not in 3.12",
            "python_version",
            "python_version = '3.12'",
            "sys_platform == win32",
            "os_name == posix",
            "extra == test",
        ] {
            assert!(
                !PythonCheck::marker_atom_holds(atom, "3.12", ""),
                "{atom} must fail closed"
            );
        }
        // A quoted operand still compares: the control case.
        assert!(PythonCheck::marker_atom_holds(
            "\"3.12\" == python_version",
            "3.12",
            ""
        ));
    }

    #[test]
    fn marker_malformed_atoms_fail_closed() {
        // Siblings of the unquoted-operand finding, same evaluator:
        // a malformed atom must be invalid, never a definite value
        // the connectives can flip or join into holding. `packaging`
        // raises InvalidMarker for each of these.
        for marker in [
            // Trailing word after a complete comparison.
            "sys_platform == 'linux' junk",
            "python_version == '3.12' garbage",
            // Trailing operator: the empty side is not an atom.
            "python_version == '3.12' and",
            "python_version == '3.12' or",
            // Bare variable, single `=` (not a PEP 508 operator).
            "python_version",
            "python_version = '3.12'",
        ] {
            assert!(
                !PythonCheck::eval_marker_expr(marker, "3.12", ""),
                "{marker} must fail closed"
            );
        }
        // Unary `not` is rejected in both the spaced and the
        // glued form (plusky CR 6399014876 comment 6): PEP 508 has
        // no unary `not`, so neither form negates anything — both
        // are invalid, whatever the inner comparison would give.
        assert!(!PythonCheck::eval_marker_expr(
            "not(python_version == '3.12')",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::eval_marker_expr(
            "not(python_version == '3.11')",
            "3.12",
            ""
        ));
        // A `;` never occurs in a valid marker: the
        // missing-requirements path drops the whole marker, like the
        // leftover path already does.
        assert!(!PythonCheck::marker_holds(
            "python_version >= '3.9'; sys_platform == 'win32'",
            "3.12"
        ));
    }

    #[test]
    fn marker_reversed_in_evaluates() {
        // A reversed `in` / `not in` is containment with the operands
        // as written. The old code left it unmatched: the fail-closed
        // backstop answered false for the pinned keys (dropping a
        // holding containment) and the fall-through answered true for
        // the rest (activating a non-holding one).
        for (marker, expected) in [
            ("\"linux\" in sys_platform", true),
            ("\"win32\" in sys_platform", false),
            ("\"linux\" not in sys_platform", false),
            ("\"win32\" not in sys_platform", true),
            ("\"x86_64\" in platform_machine", true),
            ("\"aarch64\" in platform_machine", false),
            ("\"CPython\" in platform_python_implementation", true),
            ("\"posix\" in os_name", true),
            ("\"Linux\" in platform_system", true),
            ("\"\" in extra", true),
            ("\"x\" in extra", false),
        ] {
            assert_eq!(
                PythonCheck::marker_atom_holds(marker, "3.12", ""),
                expected,
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn marker_zero_variable_atoms_are_invalid() {
        // OCR pass 1 low (python.rs:783): a comparison with no
        // bare-variable operand (`"a" == "b"`,
        // `"python_version" == "3.12"`) names no environment key:
        // `packaging` rejects it (UndefinedEnvironmentName, probed on
        // 26.3), so it is invalid — the old fall-through `Some(true)`
        // treated the requirement as applicable. Same error kind as
        // the unquoted-operand finding, in the same helper, and it
        // activates directly, without needing `not` / `or`.
        for marker in [
            "\"a\" == \"b\"",
            "\"a\" != \"b\"",
            "\"a\" == \"a\"",
            "\"a\" in \"b\"",
            "\"a\" not in \"b\"",
            "\"python_version\" == \"3.12\"",
            "\"3.12\" == \"3.12\"",
        ] {
            assert!(
                !PythonCheck::marker_holds(marker, "3.12"),
                "{marker} must fail closed"
            );
        }
    }

    #[test]
    fn marker_quoted_semicolon_is_a_value() {
        // OCR pass 1 nit: the `;` guard is about a `;` outside
        // quotes — `packaging` accepts `;` inside a quoted value.
        assert!(PythonCheck::marker_holds("sys_platform != 'a;b'", "3.12"));
        assert!(!PythonCheck::marker_holds("sys_platform == 'a;b'", "3.12"));
        assert!(PythonCheck::marker_holds_leftover_with_extra(
            "extra == 'a;b'",
            "3.12",
            "a;b"
        ));
        assert_eq!(
            PythonCheck::extra_names_in_marker("extra == 'a;b'"),
            vec!["a;b".to_string()]
        );
        // A real `;` separator still drops the whole marker.
        assert!(!PythonCheck::marker_holds(
            "python_version >= '3.9'; sys_platform == 'win32'",
            "3.12"
        ));
    }

    #[test]
    fn marker_local_version_specifiers_are_invalid() {
        // OCR pass 2, finding 3 (and finding 1): a local segment in
        // the operand. Forward, the specifier is built from the
        // operand: an ordering specifier with a local version is not
        // valid in `packaging` (Specifier('<=3.12+foo') raises
        // InvalidSpecifier), and `== '3.12+foo'` never matches a
        // candidate without the local segment — so every forward
        // ordering op and `==` are false, `!=` is true, and `~=`
        // raises (invalid). Reversed, the specifier is built from
        // the environment value, so the candidate's local segment is
        // compared away (`"3.12+foo" == python_version` holds,
        // `"3.12+foo" ~= python_version` holds). All rows probed
        // against packaging 26.3 with python_version pinned to 3.12.
        for (marker, holds) in [
            ("python_version == '3.12+foo'", false),
            ("python_version != '3.12+foo'", true),
            ("python_version < '3.13+foo'", false),
            ("python_version <= '3.12+foo'", false),
            ("python_version > '3.11+foo'", false),
            ("python_version >= '3.12+foo'", false),
            ("python_version ~= '3.12+foo'", false),
            ("python_version === '3.12+foo'", false),
            ("\"3.12+foo\" == python_version", true),
            ("\"3.12+foo\" != python_version", false),
            ("\"3.11+foo\" < python_version", true),
            ("\"3.12+foo\" <= python_version", true),
            ("\"3.13+foo\" > python_version", true),
            ("\"3.12+foo\" >= python_version", true),
            ("\"3.12+foo\" ~= python_version", true),
            ("\"3.13+foo\" ~= python_version", true),
            ("\"3.10+foo\" ~= python_version", false),
            ("\"3.12+foo\" === python_version", false),
        ] {
            assert_eq!(PythonCheck::marker_holds(marker, "3.12"), holds, "{marker}");
        }
        // A local segment in a prefix specifier is still invalid
        // forward (`== '3.12+foo.*'` is false, not a prefix match).
        assert!(!PythonCheck::marker_holds(
            "python_version == '3.12+foo.*'",
            "3.12"
        ));
        assert!(!PythonCheck::marker_holds(
            "python_version ~= '3.10+local'",
            "3.12"
        ));
    }

    #[test]
    fn marker_reversed_local_env_specifier_from_env() {
        // OCR pass 5, finding 1: in reversed form `packaging` builds
        // the specifier FROM the environment value, so a local segment
        // in the env makes ordering specifiers invalid (the
        // `_operators` fall-through: string equality for `<=` / `>=`,
        // definite false for `<` / `>`), makes `==` / `!=`
        // local-sensitive, and makes `~=` invalid. The port stripped
        // the local and compared as if the env were plain `3.12`.
        // All rows probed against packaging 26.3.
        for (marker, env, holds) in [
            ("\"3.12\" == python_version", "3.12+foo", false),
            ("\"3.12\" != python_version", "3.12+foo", true),
            ("\"3.12\" < python_version", "3.12+foo", false),
            ("\"3.12\" <= python_version", "3.12+foo", false),
            ("\"3.12\" > python_version", "3.12+foo", false),
            ("\"3.12\" >= python_version", "3.12+foo", false),
            ("\"3.12\" ~= python_version", "3.12+foo", false),
            ("\"3.12\" === python_version", "3.12+foo", false),
            ("\"3.12+foo\" == python_version", "3.12+foo", true),
            ("\"3.12.0+foo\" == python_version", "3.12+foo", true),
            ("\"3.12+bar\" == python_version", "3.12+foo", false),
            ("\"3.12+foo\" != python_version", "3.12+foo", false),
            ("\"3.13\" < python_version", "3.12+foo", false),
            ("\"3.11\" > python_version", "3.12+foo", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_reversed_unparsable_candidate_is_definite_false() {
        // OCR pass 6, finding 1: in reversed form the quoted value is
        // the candidate, and `Specifier.contains` is a definite false
        // for a candidate that is not a version — never an error.
        // The port returned `None` (via `compare_versions`), which
        // poisoned `or` branches that hold (`"garbage" ==
        // python_version or python_version == '3.12'` holds in
        // `packaging`). `!=` is false too: the `!=` specifier does
        // not contain an unparsable candidate either. All rows
        // probed against packaging 26.3.
        for (marker, env, holds) in [
            ("\"garbage\" == python_version", "3.12", false),
            ("\"garbage\" != python_version", "3.12", false),
            ("\"3.*\" == python_version", "3.12", false),
            ("\"garbage\" < python_version", "3.12", false),
            ("\"garbage\" ~= python_version", "3.12", false),
            (
                "\"garbage\" == python_version or python_version == '3.12'",
                "3.12",
                true,
            ),
            (
                "\"garbage\" != python_version or python_version == '3.12'",
                "3.12",
                true,
            ),
            (
                "\"3.*\" == python_version or python_version == '3.12'",
                "3.12",
                true,
            ),
            (
                "\"garbage\" < python_version or python_version == '3.12'",
                "3.12",
                true,
            ),
            (
                "\"garbage\" ~= python_version or python_version == '3.12'",
                "3.12",
                true,
            ),
            // The local-env variant: the specifier is built from a
            // local env, but the candidate still does not satisfy it.
            (
                "\"garbage\" == python_version or python_version == '3.12'",
                "3.12+foo",
                true,
            ),
            (
                "\"garbage\" != python_version or python_version == '3.12'",
                "3.12+foo",
                true,
            ),
            ("\"garbage\" == python_version", "3.12+foo", false),
            ("\"garbage\" != python_version", "3.12+foo", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_forward_unparsable_env_is_definite_false() {
        // OCR pass 6, finding 2: the environment value is the
        // candidate in forward form, and `Specifier.contains` is a
        // definite false for a candidate that is not a version. The
        // port fell through to the string operators, which said
        // `!=` holds at env `garbage`, and returned `None` for `~=`,
        // poisoning an `or` branch that holds. The string fallback
        // stays only when the operand is also unparsable (`!= '3.x'`
        // holds at env `garbage` — the specifier is invalid there, so
        // `packaging` compares the strings). All rows probed against
        // packaging 26.3.
        for (marker, env, holds) in [
            ("python_version != '3.12'", "garbage", false),
            ("python_version != '3.*'", "garbage", false),
            ("python_version == '3.12'", "garbage", false),
            ("python_version ~= '3.10'", "garbage", false),
            (
                "python_version ~= '3.10' or sys_platform == 'linux'",
                "garbage",
                true,
            ),
            (
                "python_version != '3.12' or sys_platform == 'linux'",
                "garbage",
                true,
            ),
            // Operand unparsable too: the string fallback is kept.
            ("python_version != '3.x'", "garbage", true),
            ("python_version == '3.x'", "garbage", false),
            ("python_version < '3.12'", "garbage", false),
            ("python_version <= '3.12'", "garbage", false),
            ("python_version > '3.12'", "garbage", false),
            ("python_version >= '3.12'", "garbage", false),
            ("python_version === '3.12'", "garbage", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_reversed_unparsable_env_falls_back_to_string_operators() {
        // OCR pass 6, finding 3: in reversed form the specifier is
        // built FROM the environment value, so an environment value
        // that is not a version makes the specifier invalid and
        // `packaging` falls back to its `_operators` table — string
        // equality for `==` / `<=` / `>=`, string inequality for
        // `!=`, a definite false for `<` / `>`. `~=` has no entry
        // there, so it stays invalid (and the whole marker is
        // invalid, i.e. false). The port returned `None` for the
        // unparsable env, dropping a requirement `packaging` holds
        // (`"garbage" == python_version` holds at env `garbage`).
        // All rows probed against packaging 26.3.
        for (marker, env, holds) in [
            ("\"garbage\" == python_version", "garbage", true),
            ("\"garbage\" <= python_version", "garbage", true),
            ("\"garbage\" >= python_version", "garbage", true),
            ("\"garbage\" < python_version", "garbage", false),
            ("\"garbage\" > python_version", "garbage", false),
            ("\"garbage\" ~= python_version", "garbage", false),
            ("\"garbage\" === python_version", "garbage", true),
            ("\"3.12\" != python_version", "garbage", true),
            ("\"3.12\" == python_version", "garbage", false),
            ("\"other\" == python_version", "garbage", false),
            ("\"other\" != python_version", "garbage", true),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_forward_invalid_prefix_at_unparsable_env_falls_back() {
        // OCR pass 7, finding 1: the forward prefix guard returned a
        // definite false for an unparsable env before checking whether
        // the `.*` operand is a valid prefix specifier at all. For an
        // invalid prefix the specifier is invalid, so `packaging`
        // falls back to the string operators — `!=` holds at env
        // `garbage`. The same strict-validity point applies to the
        // non-prefix guard (`!= '3.12_1'` holds at env `garbage`:
        // `'3.12_1'` is not a valid specifier for `packaging`). All
        // rows probed against packaging 26.3.
        for (marker, env, holds) in [
            ("python_version != 'garbage.*'", "garbage", true),
            ("python_version != 'garbage.*'", "garbage+foo", true),
            ("python_version != 'garbage.*'", "", true),
            ("python_version != '.*'", "garbage", true),
            ("python_version != '.*'", "garbage+foo", true),
            ("python_version != '.*'", "", true),
            ("python_version != '3.12a1.*'", "garbage", true),
            ("python_version != '3.12.post1.*'", "garbage", true),
            ("python_version != '3.12+foo.*'", "garbage", true),
            ("python_version != '3.12_1.*'", "garbage", true),
            ("python_version == 'garbage.*'", "garbage", false),
            ("python_version == '.*'", "garbage", false),
            (
                "python_version != 'garbage.*' or python_version == '3.12'",
                "garbage",
                true,
            ),
            ("python_version != '3.12_1'", "garbage", true),
            ("python_version != '3.12_1'", "garbage+foo", true),
            ("python_version != '3.12_1'", "", true),
            // A valid prefix still takes the definite-false guard.
            ("python_version != '3.*'", "garbage", false),
            ("python_version == '3.*'", "garbage", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_reversed_local_env_specifier_validity_first() {
        // OCR pass 7, finding 2: the reversed candidate guard ran
        // before the local-env specifier-validity check, but
        // `packaging` builds the specifier FROM the env first: when
        // the env's local segment makes that specifier invalid,
        // `contains()` is never reached — `~=` raises (the whole
        // marker is invalid, so an `or` branch must not hold) and
        // the ordering ops fall back to the string operators. For
        // `==` / `!=` with a single-`+` local env the specifier IS
        // valid, so the candidate guard still applies there
        // (`"garbage" != python_version` is false at env `3.12+foo`).
        // All rows probed against packaging 26.3.
        for (marker, env, holds) in [
            (
                "\"garbage\" ~= python_version or python_version == '3.12'",
                "3.12+foo",
                false,
            ),
            (
                "\"3.*\" ~= python_version or python_version == '3.12'",
                "3.12+foo",
                false,
            ),
            (
                "\"3.x\" ~= python_version or python_version == '3.12'",
                "3.12+foo",
                false,
            ),
            (
                "\"garbage.*\" ~= python_version or python_version == '3.12'",
                "3.12+foo",
                false,
            ),
            (
                "\"\" ~= python_version or python_version == '3.12'",
                "3.12+foo",
                false,
            ),
            (
                "\".*\" ~= python_version or python_version == '3.12'",
                "3.12+foo",
                false,
            ),
            ("\"3.12+foo+bar\" <= python_version", "3.12+foo+bar", true),
            ("\"3.12+foo+bar\" >= python_version", "3.12+foo+bar", true),
            ("\"3.12+foo+bar\" == python_version", "3.12+foo+bar", true),
            ("\"garbage\" != python_version", "3.12+foo+bar", true),
            ("\"garbage\" != python_version", "3.12+foo", false),
            ("\"garbage\" == python_version", "3.12+foo", false),
            ("\"3.12\" == python_version", "3.12+foo", false),
            ("\"3.12+foo\" == python_version", "3.12+foo", true),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_exclusion_requires_plain_bound() {
        // OCR pass 7, finding 3: both pre/post exclusion guards were
        // over-broad under packaging 26.3 — they fired whenever env
        // and bound shared a public release, but 26.3 carves out V's
        // family only when the bound itself is a plain release (no
        // pre/post/dev). With a pre/post/dev-carrying bound the
        // comparison is direct. All rows probed against packaging
        // 26.3 (including the 256-row </> matrix).
        for (marker, env, holds) in [
            ("python_version > '3.12a1'", "3.12.post1", true),
            ("python_version < '3.12.post1'", "3.12a1", true),
            ("python_version > '3.12a2'", "3.12.post2", true),
            ("python_version < '3.12.post2'", "3.12a2", true),
            ("python_version > '3.12.dev1'", "3.12.post1", true),
            ("python_version < '3.12b1'", "3.12a1", true),
            ("python_version > '3.12rc1'", "3.12.post1", true),
            ("python_version < '3.12a1'", "3.12.dev1", true),
            ("python_version > '3.12a1'", "3.12", true),
            ("python_version < '3.12.post1'", "3.12", true),
            ("python_version > '3.12.post1'", "3.12.post2", true),
            ("\"3.12a1\" < python_version", "3.12.post1", true),
            ("\"3.12.post1\" > python_version", "3.12a1", true),
            ("\"3.12.post1\" > python_version", "3.12a2", true),
            // Plain-bound pins: the exclusion still applies.
            ("python_version < '3.12'", "3.12a1", false),
            ("python_version > '3.12'", "3.12.post1", false),
            ("python_version < '3.12'", "3.12.dev1", false),
            ("python_version > '3.12'", "3.12a1", false),
            ("\"3.12a1\" < python_version", "3.12", false),
            ("\"3.12.post1\" > python_version", "3.12", false),
            ("\"3.12.dev1\" < python_version", "3.12", false),
            ("\"3.12.post1\" > python_version", "3.12.post2", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_forward_two_plus_env_is_unparsable() {
        // OCR pass 7, finding 4: the forward branch treated a
        // two-`+` environment value as parseable — `pep440_parse`
        // strips at the first `+`, so `3.12+foo+bar` passed every
        // forward "env parses" gate and compared as plain `3.12`,
        // while `packaging` rejects the env as a candidate outright
        // (`contains()` is false). The gates now use a full parse;
        // the local-stripping COMPARISON is kept for single-`+`
        // envs. All rows probed against packaging 26.3.
        for (marker, env, holds) in [
            ("python_version == '3.12'", "3.12+foo+bar", false),
            ("python_version <= '3.12'", "3.12+foo+bar", false),
            ("python_version >= '3.12'", "3.12+foo+bar", false),
            ("python_version != '3.12'", "3.12+foo+bar", false),
            ("python_version > '3.12'", "3.12+foo+bar", false),
            ("python_version < '3.12'", "3.12+foo+bar", false),
            ("python_version ~= '3.10'", "3.12+foo+bar", false),
            ("python_version == '3.*'", "3.12+foo+bar", false),
            ("python_version != '3.12+foo'", "3.12+foo+bar", false),
            // Operand unparsable too: the string fallback is kept.
            ("python_version != '3.x'", "3.12+foo+bar", true),
            // Single-`+` envs are unaffected.
            ("python_version == '3.12'", "3.12+foo", true),
            ("python_version > '3.12'", "3.12+foo", false),
            ("python_version ~= '3.10'", "3.12+foo", true),
            ("python_version == '3.*'", "3.12+foo", true),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_forward_compatible_release_validates_operand_first() {
        // OCR pass 8, finding A: in `compatible_release_holds` the
        // candidate and epoch checks ran before the operand-validity
        // check, so a single-segment operand (`~= '3'`) with an
        // unparsable candidate returned `Some(false)` where
        // `packaging` raises (the specifier is invalid, so the whole
        // marker is invalid). That definite false held an `or` branch
        // and flipped under `not`. The operand is now validated
        // fully (parse, no `+`, >= 2 segments) before the candidate.
        // All rows probed against packaging 26.3; the `not (...)`
        // rows are invalid under the unary-`not` rejection (plusky
        // CR 6399014876 comment 6), i.e. false.
        for (marker, env, holds) in [
            ("python_version ~= '3'", "3.12+foo+bar", false),
            ("not (python_version ~= '3')", "3.12+foo+bar", false),
            (
                "python_version ~= '3' or sys_platform == 'linux'",
                "3.12+foo+bar",
                false,
            ),
            (
                "python_version ~= '3' or python_version == '3.12+foo+bar'",
                "3.12+foo+bar",
                false,
            ),
            ("not (python_version ~= '0')", "garbage", false),
            (
                "python_version ~= '3' or python_version == '1!3.12'",
                "1!3.12",
                false,
            ),
            (
                "python_version ~= '3' or sys_platform == 'linux'",
                "garbage",
                false,
            ),
            ("python_version ~= '3'", "3.12", false),
            ("python_version ~= '3'", "", false),
            (
                "python_version ~= '0' or sys_platform == 'linux'",
                "3.12+foo+bar",
                false,
            ),
            // Controls: a valid operand with an unparsable candidate
            // is a definite false, so the `or` branch holds.
            (
                "python_version ~= '3.10' or sys_platform == 'linux'",
                "3.12+foo+bar",
                true,
            ),
            ("python_version ~= '3.10'", "3.12", true),
            (
                "python_version ~= '3.10' or sys_platform == 'linux'",
                "garbage",
                true,
            ),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_forward_underscore_operand_at_unparsable_env_falls_back() {
        // OCR pass 8, finding B: the forward non-prefix guard
        // requires a strictly-valid operand, so for an `_` operand
        // it did not fire at an unparsable env — and the code fell
        // through to the lenient comparison, which normalised `_`
        // to `.` and compared the two-`+` env as plain `3.12`,
        // returning True where both the raw oracle (invalid
        // specifier, string operators) and the normalised oracle
        // (unparsable candidate, `contains` is false) say False.
        // The lenient comparison never runs at an unparsable env
        // now. All rows probed against packaging 26.3.
        for (marker, env, holds) in [
            ("python_version < '3.12_1'", "3.12+foo+bar", false),
            ("python_version < '3.12_1'", "3.12+foo+bar+baz", false),
            ("python_version <= '3.12_1'", "3.12+foo+bar", false),
            ("python_version <= '3.12_1'", "3.12+foo+bar+baz", false),
            ("python_version == '3_12'", "3.12+foo+bar", false),
            ("python_version == '3_12'", "3.12+foo+bar+baz", false),
            ("python_version <= '3_12'", "3.12+foo+bar", false),
            ("python_version <= '3_12'", "3.12+foo+bar+baz", false),
            ("python_version >= '3_12'", "3.12+foo+bar", false),
            ("python_version >= '3_12'", "3.12+foo+bar+baz", false),
            ("python_version != '3.12_1'", "3.12+foo+bar", true),
            ("python_version != '3.12_1'", "3.12+foo+bar+baz", true),
            // Unary `not` is rejected (plusky CR 6399014876
            // comment 6): this row was true under the old extension
            // (negation of the false `== '3_12'`), now false.
            ("not (python_version == '3_12')", "3.12+foo+bar", false),
            (
                "python_version == '3_12' and sys_platform == 'linux'",
                "3.12+foo+bar",
                false,
            ),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_forward_local_operand_compares_with_local_kept() {
        // OCR pass 8, finding C: the forward branch used raw string
        // equality for `==` / `!=` with a local operand, missing PEP
        // 440 zero-padding (`== '3.12+foo'` holds at env `3.12.0+foo`
        // — the specifier is valid, so `packaging` uses `contains()`).
        // `==` / `!=` with a local operand now use the local-aware
        // comparison, as the reversed branch already does; the
        // ordering ops keep the string fallback (an ordering
        // specifier with a local version is invalid). All rows probed
        // against packaging 26.3.
        for (marker, env, holds) in [
            ("python_version == '3.12+foo'", "3.12.0+foo", true),
            ("python_version != '3.12+foo'", "3.12.0+foo", false),
            ("python_version == '3.12.0+foo'", "3.12+foo", true),
            ("python_version != '3.12.0+foo'", "3.12+foo", false),
            ("python_version == '3.12+foo'", "3.12+foo", true),
            ("python_version <= '3.12+foo'", "3.12.0+foo", false),
            ("python_version >= '3.12+foo'", "3.12.0+foo", false),
            ("python_version < '3.12+foo'", "3.12.0+foo", false),
            ("python_version == '3.12+foo'", "3.12", false),
            ("python_version != '3.12+foo'", "3.12", true),
            ("python_version == '3.12+foo'", "3.12+bar", false),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_reversed_compatible_release_validates_env_segments_first() {
        // OCR pass 8, finding D: the reversed candidate guard fired
        // for `~=` before the env segment-count validity check, so
        // `"X" ~= python_version` at a single-segment env (`'3'`,
        // `'0'`) returned a definite false where `packaging` raises
        // (`~=3` is an invalid specifier, so the whole marker is
        // invalid). The `~=` specifier validity (env parses with >=
        // 2 release segments) is now decided before the candidate
        // guard. All rows probed against packaging 26.3; the
        // The `not (...)` rows are invalid under the unary-`not`
        // rejection (plusky CR 6399014876 comment 6), i.e. false.
        for (marker, env, holds) in [
            (
                "\"3.*\" ~= python_version or python_version == '3'",
                "3",
                false,
            ),
            (
                "\"garbage\" ~= python_version or sys_platform == 'linux'",
                "3",
                false,
            ),
            ("not (\"garbage\" ~= python_version)", "3", false),
            (
                "\"3.*\" ~= python_version or sys_platform == 'linux'",
                "0",
                false,
            ),
            ("not (\"3.*\" ~= python_version)", "0", false),
            // Controls: a parseable candidate at a single-segment env
            // is invalid, and an unparsable candidate at a valid
            // multi-segment env is a definite false.
            ("\"3.10\" ~= python_version", "3", false),
            ("\"3.12\" ~= python_version", "3", false),
            ("\"garbage\" ~= python_version", "3.12", false),
            (
                "\"garbage\" ~= python_version or python_version == '3.12'",
                "3.12",
                true,
            ),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_invalid_specifier_falls_back_to_string_operators() {
        // OCR pass 2, finding 4: when the operand is not a valid
        // specifier for the operator, `packaging` falls back to its
        // `_operators` table (read from packaging 26.3's markers.py)
        // — string equality for `==` / `<=` / `>=`, string
        // inequality for `!=`, and a definite false for `<` / `>`.
        // The atom is a definite value, not invalid: returning
        // `None` here poisoned `or` / `and` branches that hold
        // (`python_version > '3.*' or python_version == '3.12'`
        // holds in `packaging`). `~=` has no `_operators` entry,
        // so it stays invalid (see `marker_not_propagates_invalidity`).
        // This supersedes the round-1 fail-closed pin for
        // `!= '3.x'`: the fail-closed `None` was the poison.
        for (marker, holds) in [
            ("python_version == '3.*'", true),
            ("python_version == '4.*'", false),
            ("python_version == '.*'", false),
            ("python_version == '3.x'", false),
            ("python_version == 'garbage'", false),
            ("python_version != '3.*'", false),
            ("python_version != '.*'", true),
            ("python_version != '3.x'", true),
            ("python_version != '3.'", true),
            ("python_version != 'garbage'", true),
            ("python_version < '3.*'", false),
            ("python_version <= '3.*'", false),
            ("python_version > '3.*'", false),
            ("python_version >= '3.*'", false),
            ("python_version < 'garbage'", false),
            ("python_version > '3.x'", false),
        ] {
            assert_eq!(PythonCheck::marker_holds(marker, "3.12"), holds, "{marker}");
        }
        // The `or` cases from the OCR finding: the invalid-specifier
        // branch no longer poisons the holding branch.
        for marker in [
            "python_version > '3.*' or python_version == '3.12'",
            "python_version < '3.*' or python_version == '3.12'",
            "python_version >= '3.*' or python_version == '3.12'",
            "python_version <= '3.*' or python_version == '3.12'",
            "python_version != '.*' or python_version == '3.12'",
            "python_version > '3.x' or python_version == '3.12'",
            "python_version != '3.x' or python_version == '3.12'",
            "python_version == '3.x' or python_version == '3.12'",
        ] {
            assert!(PythonCheck::marker_holds(marker, "3.12"), "{marker}");
        }
        // A definite false no longer negates to true: unary `not`
        // is rejected outright (plusky CR 6399014876 comment 6 —
        // `packaging` rejects bare `not` as InvalidRequirement).
        assert!(!PythonCheck::eval_marker_expr(
            "not python_version > '3.*'",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::eval_marker_expr(
            "not python_version == '3.x'",
            "3.12",
            ""
        ));
    }

    #[test]
    fn marker_lookalike_variables_are_invalid() {
        // OCR pass 1 nit: the var regexes are anchored, so a
        // lookalike is no longer evaluated as the key it resembles —
        // and it is invalid, not holding, because `packaging`
        // rejects the unknown key outright.
        for atom in [
            "xpython_version == '3.12'",
            "xpython_version != '3.12'",
            "myextra == 'test'",
            "xplatform_release == '6.1.0'",
        ] {
            assert!(
                !PythonCheck::marker_atom_holds(atom, "3.12", ""),
                "{atom} must fail closed"
            );
        }
        // The unevaluated keys still fail closed on their own name.
        assert!(!PythonCheck::marker_atom_holds(
            "platform_release == '6.1.0'",
            "3.12",
            ""
        ));
        // A quoted value naming a key is a value, not the variable
        // — but the bare name is unrecognized, so the atom is
        // invalid, not holding (plusky CR 6401833728 comment 2:
        // unrecognized bare names are rejected after alias
        // normalization). `not` of it stays false: the invalid atom
        // fails closed instead of negating into holding.
        assert!(!PythonCheck::marker_atom_holds(
            "foo == 'platform_release'",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::eval_marker_expr(
            "not foo == 'platform_release'",
            "3.12",
            ""
        ));
    }

    #[test]
    fn marker_reversed_variable_suffix_is_invalid() {
        // OCR pass 2, finding 2: the reversed regexes had no
        // trailing guard, so `'3.12' == python_versionx` was
        // evaluated as `python_version` — `packaging` rejects the
        // unknown key outright (InvalidMarker, probed on 26.3). The
        // guard is a negative lookahead, not just `\b`: a dotted
        // suffix (`python_version.foo`) passes `\b` but is equally
        // invalid (the string reversed regex had the same hole).
        // Forward lookalikes are covered by
        // `marker_lookalike_variables_are_invalid`.
        for atom in [
            "'3.12' == python_versionx",
            "'3.1' in python_versionx",
            "'3.12' ~= python_versionx",
            "'3.12' == python_version.foo",
            "'linux' == sys_platform.foo",
            "'3.12' == sys_platformx",
        ] {
            assert!(
                !PythonCheck::marker_atom_holds(atom, "3.12", ""),
                "{atom} must fail closed"
            );
        }
    }

    #[test]
    fn marker_reversed_pre_post_release_of_bound_excluded() {
        // OCR pass 3, low: PEP 440 excludes pre-releases of the
        // bound from `<` and post-releases of the bound from `>` —
        // `Specifier('<3.12').contains('3.12a1')` is false even
        // though `3.12a1 < 3.12`. The reversed branch flips
        // `compare_versions`, which does not know the exclusion.
        // `<=` / `>=` include them, and a pre/post-release of a
        // different version is unaffected. All rows probed against
        // packaging 26.3 with python_version pinned to 3.12.
        for (marker, holds) in [
            ("\"3.12a1\" < python_version", false),
            ("\"3.12.dev1\" < python_version", false),
            ("\"3.12.0a1\" < python_version", false),
            ("\"3.12b2\" < python_version", false),
            ("\"3.12rc1\" < python_version", false),
            ("\"3.12.post1\" > python_version", false),
            ("\"3.11a1\" < python_version", true),
            ("\"3.11.dev1\" < python_version", true),
            ("\"3.13.post1\" > python_version", true),
            ("\"3.13a1\" > python_version", true),
            ("\"3.12a1\" <= python_version", true),
            ("\"3.12.post1\" >= python_version", true),
            ("\"3.12a1\" == python_version", false),
            ("\"3.12.post1\" != python_version", true),
        ] {
            assert_eq!(PythonCheck::marker_holds(marker, "3.12"), holds, "{marker}");
        }
    }

    #[test]
    fn marker_forward_pre_post_release_env_excluded() {
        // OCR pass 4, low: the same PEP 440 exclusion, forward form.
        // The candidate here is the environment value, which is not
        // always a plain release — `marker_python_version()` takes it
        // verbatim from config / the `python(abi)` version / the
        // sitelib path, with no plain-release validation. `<V`
        // excludes pre-releases of V itself and `>V` excludes
        // post-releases of V itself, so `python_version < '3.12'` is
        // false at env `3.12a1` and `python_version > '3.12'` is
        // false at env `3.12.post1`. `<=` / `>=` include them. All
        // rows probed against packaging 26.3.
        for (marker, env, holds) in [
            ("python_version < '3.12'", "3.12a1", false),
            ("python_version < '3.12'", "3.12.dev1", false),
            ("python_version < '3.12'", "3.12.0a1", false),
            ("python_version > '3.12'", "3.12.post1", false),
            ("python_version < '3.12'", "3.11a1", true),
            ("python_version > '3.12'", "3.13.post1", true),
            ("python_version <= '3.12'", "3.12a1", true),
            ("python_version >= '3.12'", "3.12.post1", true),
            ("python_version == '3.12'", "3.12a1", false),
            ("python_version != '3.12'", "3.12.post1", true),
        ] {
            assert_eq!(
                PythonCheck::marker_holds(marker, env),
                holds,
                "{marker} @ {env}"
            );
        }
    }

    #[test]
    fn marker_missing_require_emission_pins() {
        // Emission path for both halves of the finding: a valid
        // dependency gated on a prefix / `~=` marker is wanted, so
        // its absence fires `python-missing-require`; a malformed
        // marker drops the requirement, so nothing fires.
        let config = Config::default();
        for marker in [
            "python_version == '3.*'",
            "python_version != '2.*'",
            "python_version ~= '3.10'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert_eq!(findings.len(), 1, "marker {marker}: {findings:?}");
            assert_eq!(findings[0].0, "python-missing-require");
        }
        for marker in [
            "not python_version == 3.12",
            "python_version >= '3.9' or python_version == 3.12",
            "sys_platform == win32; extra == 'test'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert!(findings.is_empty(), "marker {marker}: {findings:?}");
        }
        // Plusky CR 6399014876, emission level: the five missed
        // markers hold, so their absence fires; the three spurious
        // ones do not hold, so nothing fires.
        for marker in [
            "python_version == '3.* '",
            "python_version in'3.12'",
            "sys_platform == 'linux' or python_version in'3.10'",
            "'3.12'in python_version",
            "python_version == '3.12' or sys_platform < 'win32'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert_eq!(findings.len(), 1, "marker {marker}: {findings:?}");
            assert_eq!(findings[0].0, "python-missing-require");
        }
        for marker in [
            "python_version == '3_12'",
            "python_version < '3.12_1'",
            "not(python_version == '3.11')",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6marker; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &["python3-other"], &config);
            assert!(findings.is_empty(), "marker {marker}: {findings:?}");
        }
    }

    #[test]
    fn e3_quoted_operators_are_values_not_connectives() {
        assert_eq!(
            PythonCheck::eval_marker_expr_opt(
                "sys_platform == 'a or b' or sys_platform == 'linux'",
                "3.12",
                ""
            ),
            Some(true)
        );
        assert_eq!(
            PythonCheck::eval_marker_expr_opt("'a or b' or c", "3.12", ""),
            None
        );
    }

    #[test]
    fn e3_scan_imports_flushes_unclosed_paren_tail() {
        use crate::pkg::pkgfile::PkgFile;
        let rpm = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let mut pkg = Pkg::open_no_extract(&rpm).expect("open fixture pkg");
        let name = "/usr/lib/python3.13/site-packages/proofpkg/tail.py";
        let disk = pkg.dir_name().join(name.trim_start_matches('/'));
        std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
        std::fs::write(&disk, "from azure.mgmt import (\n    network,\n").expect("test file");
        pkg.files = vec![PkgFile {
            name: name.to_string(),
            ..Default::default()
        }];
        let got = PythonCheck::scan_imports(&pkg);
        assert!(got.contains("azure.mgmt.network"), "{got:?}");
    }

    #[test]
    fn requires_txt_parses_names() {
        let content = "backcall\ndecorator\njedi>=0.16\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        assert_eq!(reqs.len(), 3);
        assert_eq!(reqs[0].name, "backcall");
        assert_eq!(reqs[2].name, "jedi");
    }

    #[test]
    fn requires_txt_section_markers_are_respected() {
        // python_version < "3.10" does not hold for 3.12: the
        // requirement carries the section marker (importlib
        // appends it), so it never emits, but the leftover
        // check still sees it.
        let content = "backcall\n[:python_version < \"3.10\"]\ntyping_extensions\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        assert_eq!(reqs.len(), 2);
        assert_eq!(reqs[0].name, "backcall");
        assert_eq!(reqs[1].name, "typing_extensions");
        assert!(!PythonCheck::marker_holds(
            reqs[1].marker.as_deref().unwrap(),
            "3.12"
        ));
    }

    #[test]
    fn requires_txt_line_is_unicode_trimmed_like_importlib() {
        // CR 6408081707: importlib.metadata strips the whole
        // requires.txt line (str.strip) before parsing, so Unicode
        // whitespace at the line edges never reaches the marker
        // parser. Inside the marker, and for Requires-Dist, the
        // stricter space/tab rule still applies.
        for suffix in ["", "\t", "\u{a0}", "\u{2003}"] {
            let content = format!("w6marker; python_version == '3.12'{suffix}\n");
            let reqs = PythonCheck::parse_requirements(&content, false, "3.12");
            assert_eq!(reqs.len(), 1, "suffix {suffix:?}");
            assert_eq!(reqs[0].name, "w6marker", "suffix {suffix:?}");
            let marker = reqs[0].marker.as_deref().expect("marker");
            assert!(
                PythonCheck::marker_holds(marker, "3.12"),
                "suffix {suffix:?} marker {marker:?}"
            );
        }
        // Leading Unicode whitespace is stripped the same way.
        let reqs = PythonCheck::parse_requirements(
            "\u{a0}w6marker; python_version == '3.12'\n",
            false,
            "3.12",
        );
        assert_eq!(reqs[0].name, "w6marker");
        // Interior Unicode whitespace makes the requirement
        // invalid for packaging; it is dropped, not emitted.
        let reqs = PythonCheck::parse_requirements(
            "w6marker; python_version\u{a0}== '3.12'\n",
            false,
            "3.12",
        );
        assert!(reqs.is_empty());
        // Requires-Dist keeps the strict rule at the marker edge.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: w6marker; python_version == '3.12'\u{a0}\n",
            true,
            "3.12",
        );
        assert!(reqs.is_empty());
    }

    #[test]
    fn requires_txt_python_strip_and_splitlines() {
        // Python str.strip also removes U+001C..U+001F, which
        // Unicode White_Space (Rust trim) does not; importlib
        // strips them at requires.txt line edges.
        for suffix in ["\u{1c}", "\u{1f}"] {
            let content = format!("w6marker; python_version == '3.12'{suffix}\n");
            let reqs = PythonCheck::parse_requirements(&content, false, "3.12");
            assert_eq!(reqs.len(), 1, "suffix {suffix:?}");
            assert_eq!(reqs[0].name, "w6marker", "suffix {suffix:?}");
            let marker = reqs[0].marker.as_deref().expect("marker");
            assert!(
                PythonCheck::marker_holds(marker, "3.12"),
                "suffix {suffix:?}"
            );
        }
        // A lone U+001F line and a U+001F-prefixed comment are
        // empty/comment lines after stripping, not requirements.
        let reqs =
            PythonCheck::parse_requirements("\u{1f}\n\u{1f}# comment\nw6marker\n", false, "3.12");
        assert_eq!(reqs.len(), 1);
        assert_eq!(reqs[0].name, "w6marker");
        // Python str.splitlines also splits on U+2028/U+2029,
        // U+000B/U+000C, U+0085, U+001C..U+001E and a lone CR.
        for sep in [
            "\u{2028}", "\u{2029}", "\u{b}", "\u{c}", "\u{85}", "\u{1c}", "\r",
        ] {
            let content = format!("w6marker{sep}otherreq\n");
            let reqs = PythonCheck::parse_requirements(&content, false, "3.12");
            let names: Vec<&str> = reqs.iter().map(|r| r.name.as_str()).collect();
            assert_eq!(names, ["w6marker", "otherreq"], "sep {sep:?}");
        }
    }

    #[test]
    fn unicode_whitespace_in_requirement_head_is_invalid() {
        // Packaging rejects Unicode whitespace in the requirement
        // head; the reference drops such requirements instead of
        // trimming the whitespace away and emitting them.
        for content in [
            "w6marker\u{a0}; python_version == '3.12'\n",
            "w6marker[\u{a0}extra]; python_version == '3.12'\n",
            "w6marker \u{a0}>=1; python_version == '3.12'\n",
        ] {
            let reqs = PythonCheck::parse_requirements(content, false, "3.12");
            assert!(
                reqs.is_empty(),
                "egg-info {content:?} -> {} reqs",
                reqs.len()
            );
        }
        for value in [
            "\u{a0}w6marker; python_version == '3.12'",
            "w6marker\u{a0}; python_version == '3.12'",
            "w6marker[\u{a0}extra]; python_version == '3.12'",
            "w6marker \u{a0}>=1; python_version == '3.12'",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: {value}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            assert!(
                reqs.is_empty(),
                "Requires-Dist {value:?} -> {} reqs",
                reqs.len()
            );
        }
    }

    #[test]
    fn packaging_valid_head_whitespace_is_kept() {
        // Packaging allows Unicode whitespace after a specifier
        // operator and inside a URL token; only the positions it
        // rejects make the requirement invalid.
        for content in [
            "w6marker>=\u{a0}1\n",
            "w6marker>=\u{2003}1, <\u{a0}2\n",
            "w6marker (>= \u{a0}1)\n",
            "w6marker @ https://example.com/x\u{a0}y.whl\n",
            "w6marker @\u{a0}https://example.com/x.whl\n",
        ] {
            let reqs = PythonCheck::parse_requirements(content, false, "3.12");
            assert_eq!(reqs.len(), 1, "egg-info {content:?}");
            assert_eq!(reqs[0].name, "w6marker", "egg-info {content:?}");
        }
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: w6marker>=\u{a0}1\n",
            true,
            "3.12",
        );
        assert_eq!(reqs.len(), 1);
        assert_eq!(reqs[0].name, "w6marker");
    }

    #[test]
    fn whitespace_invalid_marker_drops_requirement() {
        // A marker carrying Unicode whitespace outside quotes is
        // an InvalidRequirement for packaging; the reference
        // drops it, so a sole such requirement leaves the
        // distribution with no requirements at all. Quoted
        // whitespace stays valid.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: w6marker; python_version == '3.12'\u{a0}\n",
            true,
            "3.12",
        );
        assert!(reqs.is_empty(), "Requires-Dist trailing NBSP");
        let reqs = PythonCheck::parse_requirements(
            "w6marker; python_version\u{a0}== '3.12'\n",
            false,
            "3.12",
        );
        assert!(reqs.is_empty(), "egg-info interior NBSP");
        let reqs = PythonCheck::parse_requirements(
            "[extra:\u{a0}python_version == '3.12']\nw6marker\n",
            false,
            "3.12",
        );
        assert!(reqs.is_empty(), "section marker NBSP");
        let reqs = PythonCheck::parse_requirements(
            "w6marker; sys_platform == 'linux\u{a0}'\n",
            false,
            "3.12",
        );
        assert_eq!(reqs.len(), 1, "quoted NBSP is valid");
    }

    #[test]
    fn empty_and_colon_only_sections_are_plain() {
        // importlib quoted_marker: an empty extra and empty
        // markers produce no condition; empty markers with a
        // named extra produce only the extra condition.
        for content in ["[]\nw6marker\n", "[:]\nw6marker\n"] {
            let reqs = PythonCheck::parse_requirements(content, false, "3.12");
            assert_eq!(reqs.len(), 1, "{content:?}");
            assert_eq!(reqs[0].name, "w6marker", "{content:?}");
            assert!(
                reqs[0].marker.is_none(),
                "{content:?} -> {:?}",
                reqs[0].marker
            );
        }
        for (content, marker) in [
            ("[extra:]\nw6marker\n", "extra == \"extra\""),
            ("[ :]\nw6marker\n", "extra == \" \""),
        ] {
            let reqs = PythonCheck::parse_requirements(content, false, "3.12");
            assert_eq!(reqs.len(), 1, "{content:?}");
            assert_eq!(reqs[0].marker.as_deref(), Some(marker), "{content:?}");
        }
    }

    #[test]
    fn ocr_sibling_whitespace_cases() {
        // Whitespace-only section marker: importlib synthesizes
        // `( ) and extra == "extra"`, packaging-invalid, dropped.
        for content in ["[extra: ]\nw6marker\n", "[ : ]\nw6marker\n"] {
            let reqs = PythonCheck::parse_requirements(content, false, "3.12");
            assert!(reqs.is_empty(), "{content:?}");
        }
        // Section brackets strip like importlib strip('[]').
        for content in ["[]]\nw6marker\n", "[[]\nw6marker\n"] {
            let reqs = PythonCheck::parse_requirements(content, false, "3.12");
            assert_eq!(reqs.len(), 1, "{content:?}");
            assert!(reqs[0].marker.is_none(), "{content:?}");
        }
        // URL token runs to space/tab; a `;` inside it is not a
        // marker separator, and junk after it is invalid.
        let reqs = PythonCheck::parse_requirements(
            "w6marker @ https://example.com/x;\u{a0}y\n",
            false,
            "3.12",
        );
        assert_eq!(reqs.len(), 1);
        assert!(reqs[0].marker.is_none());
        let reqs = PythonCheck::parse_requirements(
            "w6marker @ https://example.com/x;python_version=='2.7'\n",
            false,
            "3.12",
        );
        assert_eq!(reqs.len(), 1);
        assert!(reqs[0].marker.is_none());
        for content in [
            "w6marker @\u{a0} https://example.com/x\n",
            "w6marker @ https://example.com/x \u{a0}; python_version == '3.12'\n",
            "w6marker>\u{a0}=1\n",
            "w6marker==\u{a0}=1\n",
            "w6marker[extra>=\u{a0}]\n",
        ] {
            let reqs = PythonCheck::parse_requirements(content, false, "3.12");
            assert!(reqs.is_empty(), "{content:?} -> {} reqs", reqs.len());
        }
        // In Requires-Dist the trailing NBSP is not stripped.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: w6marker[extra@x]\u{a0}\n",
            true,
            "3.12",
        );
        assert!(reqs.is_empty(), "extra@x trailing NBSP");
        // Escaped quote does not extend the quoted string for
        // whitespace purposes: the NBSP is outside it.
        let reqs = PythonCheck::parse_requirements(
            "w6marker; sys_platform == 'lin\\'\u{a0}x'\n",
            false,
            "3.12",
        );
        assert!(reqs.is_empty(), "escaped quote NBSP");
        // Floor/ceiling see U+001C after the operator.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: w6marker>=\u{1c}1, <\u{1c}2\n",
            true,
            "3.12",
        );
        assert_eq!(reqs.len(), 1);
        assert!(PythonCheck::metadata_floor(&reqs[0]).is_some());
    }

    #[test]
    fn ocr_round4_whitespace_cases() {
        // `@` inside a marker is not a URL separator.
        let reqs =
            PythonCheck::parse_requirements("w6marker; sys_platform in 'win32@x'\n", false, "3.12");
        assert_eq!(reqs.len(), 1);
        assert_eq!(reqs[0].name, "w6marker");
        assert!(reqs[0].marker.is_some());
        // `===` arbitrary version may start with punctuation.
        for content in ["w6marker===\u{a0}-foo\n", "w6marker===\u{a0}*\n"] {
            let reqs = PythonCheck::parse_requirements(content, false, "3.12");
            assert_eq!(reqs.len(), 1, "{content:?}");
        }
        // Unterminated quoted marker string is invalid.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: w6marker; sys_platform == 'linux\u{a0}\n",
            true,
            "3.12",
        );
        assert!(reqs.is_empty(), "unterminated quote");
        // Packaging Version strips Python whitespace incl.
        // U+001C/U+001F around a quoted marker version.
        for marker in [
            "python_version == '\u{1c}3.12'",
            "python_version == '3.12\u{1f}'",
        ] {
            assert!(PythonCheck::marker_holds(marker, "3.12"), "{marker:?}");
        }
    }

    #[test]
    fn ocr_round5_whitespace_cases() {
        // `===` with an empty arbitrary version after Python
        // whitespace is packaging-valid.
        for content in [
            "w6marker===\u{a0}; python_version == '3.12'\n",
            "w6marker>=1,===\u{a0}\n",
            "w6marker[extra]===\u{a0}\n",
        ] {
            let reqs = PythonCheck::parse_requirements(content, false, "3.12");
            assert_eq!(reqs.len(), 1, "{content:?}");
        }
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: w6marker===\u{a0}\n",
            true,
            "3.12",
        );
        assert_eq!(reqs.len(), 1);
        // Reversed `===` compares the candidate raw (packaging
        // 26.3, corpus-pinned), unlike the forward operand.
        assert!(!PythonCheck::marker_holds(
            "'\u{1c}3.12' === python_version",
            "3.12"
        ));
    }

    #[test]
    fn ocr_round6_whitespace_cases() {
        // Wildcard prefix with interior U+001C is an invalid
        // specifier for packaging: the marker does not hold.
        assert!(!PythonCheck::marker_holds(
            "python_version == '3\u{1c}.*'",
            "3.12"
        ));
        // A U+001C-only line ends the METADATA header block.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\n\u{1c}\nRequires-Dist: w6marker\n",
            true,
            "3.12",
        );
        assert!(reqs.is_empty(), "U+001C blank line terminates headers");
    }

    #[test]
    fn ocr_round22_arbitrary_token_cases() {
        let reqs = |content: &str| PythonCheck::parse_requirements(content, false, "3.12");
        for good in [
            "w===foo,=== , ==1",
            "w=== , , ==1",
            "w=== ,,==1",
            "w===foo,==1",
            "w>=1, <2",
        ] {
            assert_eq!(reqs(&format!("{good}\n")).len(), 1, "{good:?}");
        }
        for bad in [
            "w=== ,>= 2",
            "w=== ,==1, ==1",
            "w===foo, ==1",
            "w>=1,,<2",
            "w==1po\u{17f}t1",
        ] {
            assert!(reqs(&format!("{bad}\n")).is_empty(), "{bad:?}");
        }
    }

    #[test]
    fn ocr_round21_arbitrary_reset_cr_cases() {
        let reqs =
            |content: &str, meta: bool| PythonCheck::parse_requirements(content, meta, "3.12");
        for good in [
            "w===foo,==1 , >=2",
            "w===foo, ,==1",
            "w===foo,==1, ,>=2",
            "w (===foo, ,==1)",
        ] {
            assert_eq!(reqs(&format!("{good}\n"), false).len(), 1, "{good:?}");
        }
        for bad in ["w=== , ==1", "w>=1,=== , ==1", "w (=== , ==1)"] {
            assert!(reqs(&format!("{bad}\n"), false).is_empty(), "{bad:?}");
        }
        assert!(reqs(
            "Metadata-Version: 2.1\nRequires-Dist: foo @ https://e/a\r ; python_version == '3.12'\n",
            true
        )
        .is_empty());
    }

    #[test]
    fn ocr_round20_arbitrary_remainder_fold_cases() {
        let reqs =
            |content: &str, meta: bool| PythonCheck::parse_requirements(content, meta, "3.12");
        // Clauses after a comma attached to a === token carry
        // no whitespace; empty clauses there are allowed.
        for bad in [
            "w===foo,== 1",
            "w===foo,>= 1",
            "w===foo,=== bar",
            "w===foo,==1,>= 2",
            "w=== foo, ==1",
        ] {
            assert!(reqs(&format!("{bad}\n"), false).is_empty(), "{bad:?}");
        }
        for good in ["w===foo,,==1", "w===foo,==1,,>=2", "w===foo,==1"] {
            assert_eq!(reqs(&format!("{good}\n"), false).len(), 1, "{good:?}");
        }
        // Folded continuation redent: tab lead and spaces
        // beyond eight stay, packaging rejects in URL position.
        for bad in [
            "Metadata-Version: 2.1\nRequires-Dist: foo @ https://e/a\n\tjunk\n",
            "Metadata-Version: 2.1\nRequires-Dist: foo @ https://e/a\n         junk\n",
            "Metadata-Version: 2.1\nRequires-Dist: foo @\n\thttps://e/a\n",
        ] {
            assert!(reqs(bad, true).is_empty(), "{bad:?}");
        }
        assert_eq!(
            reqs(
                "Metadata-Version: 2.1\nRequires-Dist: foo @ https://e/a\n junk\n",
                true
            )
            .len(),
            1
        );
        // Lone CR before a continuation is a fold boundary
        // (PathDistribution reads with universal newlines).
        assert_eq!(
            reqs(
                "Metadata-Version: 2.1\nRequires-Dist: w6marker @\r https://e/x\n",
                true
            )
            .len(),
            1
        );
    }

    #[test]
    fn ocr_round19_arbitrary_whitespace_cases() {
        let reqs =
            |content: &str, meta: bool| PythonCheck::parse_requirements(content, meta, "3.12");
        // Python whitespace inside a === token is invalid even
        // after an operator-like suffix.
        for bad in [
            "w===a>=\u{a0}b",
            "w===a==\u{a0}b",
            "w (===a>=\u{a0}b)",
            "w>=1,===a>=\u{2003}b",
        ] {
            assert!(reqs(&format!("{bad}\n"), false).is_empty(), "{bad:?}");
            assert!(
                reqs(
                    &format!("Metadata-Version: 2.1\nRequires-Dist: {bad}\n"),
                    true
                )
                .is_empty(),
                "{bad:?}"
            );
        }
        // Leading whitespace before the token stays valid.
        assert_eq!(reqs("w===\u{a0}foo\n", false).len(), 1);
    }

    #[test]
    fn ocr_round18_arbitrary_comma_space_cases() {
        let reqs =
            |content: &str, meta: bool| PythonCheck::parse_requirements(content, meta, "3.12");
        // === token with comma attached then space is invalid,
        // parenthesised or not.
        for bad in ["w (===foo, ==1)", "w[extra] (===foo, ==1)", "w===foo, ==1"] {
            assert!(reqs(&format!("{bad}\n"), false).is_empty(), "{bad:?}");
            assert!(
                reqs(
                    &format!("Metadata-Version: 2.1\nRequires-Dist: {bad}\n"),
                    true
                )
                .is_empty(),
                "{bad:?}"
            );
        }
        for good in ["w (===foo,==1)", "w (===foo , ==1)", "w (==1, ===foo)"] {
            assert_eq!(reqs(&format!("{good}\n"), false).len(), 1, "{good:?}");
        }
    }

    #[test]
    fn ocr_round17_version_syntax_cases() {
        let reqs = |content: &str| PythonCheck::parse_requirements(content, false, "3.12");
        for bad in [
            "w==vv1",
            "w==vV1.2",
            "w==vv1!1",
            "w==vv1.*",
            "w~=vV1.2",
            "w==1a1a1",
            "w==1alpha1beta1",
            "w==1rc1alpha1",
            "w==1post1pre1",
            "w==1dev1post1",
            "w==1a1.post1.post2",
            "w==1---a1",
            "w==1__a1",
            "w==1..a1",
            "w==1a..1",
            "w==1a1---",
            "w==1a1-",
            "w==999999999999999999999a1a1",
            "w==1_0",
            "w==1.0_1",
            "w~=1_0",
            "w==1_0.*",
            "w>=1_0",
            "w==v1_0",
            "w==1_0!1.0",
            "w==1!1_0",
            "w==1.0a1_2",
            "w==999999999999999999999_1",
            "w==999999999999999999999.1_2",
        ] {
            assert!(reqs(&format!("{bad}\n")).is_empty(), "{bad:?}");
        }
        for good in [
            "w==1a..post1",
            "w==1a.-1",
            "w==1a",
            "w==1a-",
            "w==1post",
            "w==1dev",
            "w==v1",
            "w==1a1dev1",
            "w==999999999999999999999a1",
            "w==1.0_a1",
            "w==1.0_post1",
            "w==1.0+local_1",
            "w===1_0",
        ] {
            assert_eq!(reqs(&format!("{good}\n")).len(), 1, "{good:?}");
        }
    }

    #[test]
    fn ocr_round16_section_marker_wrap_cases() {
        // Named-section markers are wrapped by importlib:
        // `(markers) and extra == "name"` — a marker that only
        // parses once wrapped is kept.
        for good in [
            "[extra:python_version == '3.12') and (python_version == '3.12']\nw6marker\n",
            "[extra:python_version == '3.12') or (python_version == '2.7']\nw6marker\n",
        ] {
            assert_eq!(
                PythonCheck::parse_requirements(good, false, "3.12").len(),
                1,
                "{good:?}"
            );
        }
        // [:marker] appends unwrapped: still raw-validated.
        assert!(
            PythonCheck::parse_requirements(
                "[:python_version == '3.12') and (python_version == '3.12']\nw6marker\n",
                false,
                "3.12"
            )
            .is_empty()
        );
    }

    #[test]
    fn ocr_round15_huge_fold_header_cases() {
        let reqs =
            |content: &str, meta: bool| PythonCheck::parse_requirements(content, meta, "3.12");
        // Huge version segments are packaging-valid.
        for good in [
            "w==999999999999999999999",
            "w>=18446744073709551616",
            "w==999999999999999999999!1",
            "w~=999999999999999999999.1",
            "w==999999999999999999999.*",
        ] {
            assert_eq!(reqs(&format!("{good}\n"), false).len(), 1, "{good:?}");
        }
        // Empty-name header: its continuation must not append to
        // the previous field.
        let kept = reqs(
            "Metadata-Version: 2.1\nRequires-Dist: first\n: junk\n cont\nRequires-Dist: second\n",
            true,
        );
        assert_eq!(
            kept.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
            ["first", "second"]
        );
        // Fold leniency only for the pinned parenthesised form.
        assert!(
            reqs(
                "Metadata-Version: 2.1\nRequires-Dist: w6marker >=1,\n <2\n",
                true
            )
            .is_empty()
        );
        assert!(
            reqs(
                "Metadata-Version: 2.1\nRequires-Dist: w6marker (\n >=1)\n",
                true
            )
            .is_empty()
        );
        assert_eq!(
            reqs(
                "Metadata-Version: 2.1\nRequires-Dist: foo (>=1.0,\n <2.0)\n",
                true
            )
            .len(),
            1
        );
    }

    #[test]
    fn ocr_round14_invalid_marker_cases() {
        let reqs =
            |content: &str, meta: bool| PythonCheck::parse_requirements(content, meta, "3.12");
        // [:invalid] section marker drops like the named form.
        for bad in [
            "[:garbage]\nw6marker\n",
            "[:python_version==]\nw6marker\n",
            "[:()]\nw6marker\n",
            "[::]\nw6marker\n",
        ] {
            assert!(reqs(bad, false).is_empty(), "{bad:?}");
        }
        // Plain ;-joined marker without an extra condition is
        // packaging-invalid and drops; the extra-mentioning
        // joined form is the pinned leftover divergence.
        assert!(reqs("w6marker; python_version == '3.12'; garbage\n", false).is_empty());
        assert!(reqs("w6marker;; python_version == '3.12'\n", false).is_empty());
        assert!(
            reqs(
                "Metadata-Version: 2.1\nRequires-Dist: w6marker; sys_platform == 'a;b'; garbage\n",
                true
            )
            .is_empty()
        );
        assert_eq!(
            reqs(
                "w6marker; sys_platform == 'win32'; extra == 'test'\n",
                false
            )
            .len(),
            1
        );
    }

    #[test]
    fn ocr_round13_section_name_paren_cases() {
        let reqs = |content: &str| PythonCheck::parse_requirements(content, false, "3.12");
        // [:marker] appends a second ; part in importlib: a
        // requirement with its own marker drops; without one it
        // carries the section marker (holds or not).
        assert!(
            reqs("[:python_version == '3.12']\nw6marker; python_version == '3.12'\n").is_empty()
        );
        let kept = reqs("[:python_version == '2.7']\nw6marker\n");
        assert_eq!(kept.len(), 1);
        assert!(!PythonCheck::marker_holds(
            kept[0].marker.as_deref().unwrap(),
            "3.12"
        ));
        // Trailing underscore is part of a packaging identifier.
        for good in [
            "w_",
            "w__",
            "w_a_",
            "w._",
            "w-_",
            "9_",
            "w[e_]",
            "w_[e_]>=1",
        ] {
            assert_eq!(reqs(&format!("{good}\n")).len(), 1, "{good:?}");
        }
        // === arbitrary version token excludes ')'.
        for bad in ["w===a)", "w===)", "w===a)b", "w>=1,===a)", "w (===a))"] {
            assert!(reqs(&format!("{bad}\n")).is_empty(), "{bad:?}");
        }
        // Parenthesised direct URL is invalid.
        for bad in ["w (@ https://e/x)", "w[extra] (@ https://e/x)"] {
            assert!(reqs(&format!("{bad}\n")).is_empty(), "{bad:?}");
        }
        // Section extra name that makes the synthesized marker
        // invalid drops.
        for bad in [
            "[a\"b\"c]\nw6marker\n",
            "[\"a\"]\nw6marker\n",
            "[a\\]\nw6marker\n",
        ] {
            assert!(reqs(bad).is_empty(), "{bad:?}");
        }
    }

    #[test]
    fn ocr_round12_extras_fold_url_cases() {
        let names = |content: &str, meta: bool| {
            PythonCheck::parse_requirements(content, meta, "3.12")
                .iter()
                .map(|r| r.name.clone())
                .collect::<Vec<_>>()
        };
        // Whitespace-only extras bracket is packaging-valid.
        assert_eq!(names("foo[ ]\n", false), ["foo"]);
        assert_eq!(names("foo[\t]\n", false), ["foo"]);
        for bad in ["foo[,]", "foo[ , ]", "foo[,bar]", "foo[bar,]"] {
            assert!(names(&format!("{bad}\n"), false).is_empty(), "{bad:?}");
        }
        // Folded URL Requires-Dist follows the PathDistribution
        // pipeline: continuation leading whitespace is stripped.
        assert!(names(
            "Metadata-Version: 2.1\nRequires-Dist: foo @ https://e/a\n ; python_version==\'3.12\'\n",
            true
        )
        .is_empty());
        assert_eq!(
            names(
                "Metadata-Version: 2.1\nRequires-Dist: foo @ https://e/a\n junk\n",
                true
            ),
            ["foo"]
        );
        assert_eq!(
            names(
                "Metadata-Version: 2.1\nRequires-Dist: foo @\n https://e/a\n",
                true
            ),
            ["foo"]
        );
    }

    #[test]
    fn ocr_round11_bracket_fold_section_cases() {
        let names = |content: &str, meta: bool| {
            PythonCheck::parse_requirements(content, meta, "3.12")
                .iter()
                .map(|r| r.name.clone())
                .collect::<Vec<_>>()
        };
        // Brackets inside a URL token or === version are not the
        // extras bracket.
        for good in [
            "w @ https://x/[,]",
            "w @ https://x/[a][b]",
            "w[extra] @ https://x/[,]",
            "w===a[b][c]",
            "w[extra]===a[b]",
            "w (===a[b][c])",
        ] {
            assert_eq!(names(&format!("{good}\n"), false).len(), 1, "{good:?}");
        }
        for bad in ["w[extra,]", "w[extra][other]", "w===a[,]"] {
            assert!(names(&format!("{bad}\n"), false).is_empty(), "{bad:?}");
        }
        // Folded Requires-Dist: the email value keeps the
        // newline, which packaging rejects outside the
        // after-operator position.
        for bad in [
            "Metadata-Version: 2.1\nRequires-Dist: w;\n python_version==\'3.12\'\n",
            "Metadata-Version: 2.1\nRequires-Dist: w\n >=1\n",
            "Metadata-Version: 2.1\nRequires-Dist: w; python_version\n == \'3.12\'\n",
        ] {
            assert!(names(bad, true).is_empty(), "{bad:?}");
        }
        assert_eq!(
            names("Metadata-Version: 2.1\nRequires-Dist: w>=\n 1\n", true),
            ["w"]
        );
        // Named-section marker that does not parse drops.
        for bad in [
            "[extra:garbage]\nw\n",
            "[extra:python_version==]\nw\n",
            "[extra:()]\nw\n",
        ] {
            assert!(names(bad, false).is_empty(), "{bad:?}");
        }
    }

    #[test]
    fn ocr_round10_fragment_validity_cases() {
        // Splitline fragments packaging rejects drop, as the
        // reference drops them; valid fragments stay.
        let names = |content: &str| {
            PythonCheck::parse_requirements(content, false, "3.12")
                .iter()
                .map(|r| r.name.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(names("w6marker>=\u{1c}1\n"), ["1"]);
        assert_eq!(names("[extra\u{1c}]\nw6marker\n"), ["w6marker"]);
        assert!(names("w6marker; sys_platform == 'lin\u{1c}ux'\n").is_empty());
        assert!(names("w6marker;\u{1c}python_version == '3.12'\n").is_empty());
        // The same validity rule for plain invalid requirements.
        for bad in [
            "w6marker>=",
            "]",
            "ux'",
            "python_version == '3.12'",
            "w6marker[extra@x]",
            "w6marker[extra,]",
            "w6marker~=1",
            "w6marker>=1.*",
            "w6marker>=1+local",
            "w6marker@",
            "-w6marker",
            "w6marker-",
            "w6marker; garbage",
            "w6marker;",
            "w6marker[extra][other]",
        ] {
            assert!(names(&format!("{bad}\n")).is_empty(), "{bad:?}");
        }
        for good in [
            "w6marker",
            "w6marker[]",
            "w6marker>=1,",
            "w6marker=== ",
            "w6marker==1.*",
            "w6marker==1+local",
            "w6marker~=1.0",
            "w6marker ( >=1 )",
            "w6marker[extra]>=1",
            "1",
        ] {
            assert_eq!(names(&format!("{good}\n")).len(), 1, "{good:?}");
        }
    }

    #[test]
    fn ocr_round9_whitespace_cases() {
        // A header name with any character outside printable
        // ASCII (33..=126) is not a header either: the email
        // parser treats the line as the body start. Covers
        // non-space/tab Python whitespace in/leading the name
        // and non-ASCII letters.
        for bad in [
            "Requires-Dist\u{a0}: w6marker",
            "\u{a0}Requires-Dist: w6marker",
            "Requires-Dist\u{2003}: w6marker",
            "Requires-Dist\u{1c}: w6marker",
            "Requires-Dist\u{e9}: w6marker",
        ] {
            let content = format!("Metadata-Version: 2.1\n{bad}\nRequires-Dist: other\n");
            assert!(
                PythonCheck::metadata_headers(&content, "Requires-Dist").is_empty(),
                "{bad:?}"
            );
        }
    }

    #[test]
    fn ocr_round8_whitespace_cases() {
        // Direct-URL name extraction with no space before `@`, and
        // a tab before the spaced `@`: packaging parses the name
        // `w6marker` in both.
        for req in [
            "w6marker@https://example.com/x",
            "w6marker@@https://example.com/x",
            "w6marker\t@ https://example.com/x",
        ] {
            let parsed = PythonCheck::split_marker(req);
            assert_eq!(parsed.name, "w6marker", "{req:?}");
        }
        // METADATA with lone-CR line endings: email/importlib use
        // universal newlines.
        let content = "Metadata-Version: 2.1\rRequires-Dist: w6marker\r";
        assert_eq!(
            PythonCheck::metadata_headers(content, "Requires-Dist"),
            ["w6marker"]
        );
        // A header name with space/tab before the colon is not a
        // header: the email parser treats the line as the body
        // start, swallowing following headers too.
        for bad in ["Requires-Dist : w6marker", "Requires-Dist\t: w6marker"] {
            let content = format!("Metadata-Version: 2.1\n{bad}\nRequires-Dist: other\n");
            assert!(
                PythonCheck::metadata_headers(&content, "Requires-Dist").is_empty(),
                "{bad:?}"
            );
        }
    }

    #[test]
    fn ocr_round7_whitespace_cases() {
        // A space/tab-led line is a folded continuation, never
        // the blank separator, even when only U+001C follows.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\n \u{1c}\nRequires-Dist: w6marker\n",
            true,
            "3.12",
        );
        assert_eq!(reqs.len(), 1);
        assert_eq!(reqs[0].name, "w6marker");
        // Space/tab-only lines are continuations too.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\n \nRequires-Dist: w6marker\n",
            true,
            "3.12",
        );
        assert_eq!(reqs.len(), 1);
    }

    #[test]
    fn extra_markers_are_skipped() {
        let content = "foo; extra == \"test\"\nbar\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        // `foo` has an extra marker, which marker_holds rejects.
        assert!(reqs.iter().any(|r| r.name == "foo"));
        assert!(!PythonCheck::marker_holds("extra == \"test\"", "3.12"));
    }

    #[test]
    fn leftover_pep503_canonical_names_match() {
        // PEP 503 canonical form equates `-`, `_` and `.` in
        // distribution names: metadata declaring `jaraco-classes`
        // accounts for the RPM require `python3-jaraco.classes`
        // (mistral-vibe), and the mirror image holds too. The
        // reference compares raw `-`/`_` variants only and reports
        // both pairs.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: jaraco-classes\n",
            true,
            "3.13",
        );
        let got = PythonCheck::leftover_require_strings(
            &["python3-jaraco.classes".to_string()],
            &[(&reqs, "3.13")],
            &HashMap::new(),
        );
        assert!(got.is_empty(), "unexpected leftovers: {got:?}");

        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: jaraco.classes\n",
            true,
            "3.13",
        );
        let got = PythonCheck::leftover_require_strings(
            &["python3-jaraco-classes".to_string()],
            &[(&reqs, "3.13")],
            &HashMap::new(),
        );
        assert!(got.is_empty(), "unexpected leftovers: {got:?}");

        // Near miss: a different distribution under the same
        // namespace prefix is not the declared one and still fires.
        let got = PythonCheck::leftover_require_strings(
            &["python3-jaraco-context".to_string()],
            &[(&reqs, "3.13")],
            &HashMap::new(),
        );
        assert_eq!(got, vec!["python3-jaraco-context".to_string()]);
    }

    #[test]
    fn leftover_sees_dotted_flavour_spelling() {
        // A dotted-flavour require (`python3.13-foo`) is a
        // leftover like the plain spelling, not a shape to skip;
        // a dotted-flavour require of a declared distribution is
        // satisfied like any other.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: dulwich\n",
            true,
            "3.13",
        );
        let got = PythonCheck::leftover_require_strings(
            &["python3.13-foo".to_string()],
            &[(&reqs, "3.13")],
            &HashMap::new(),
        );
        assert_eq!(got, vec!["python3.13-foo".to_string()]);
        let got = PythonCheck::leftover_require_strings(
            &["python3.13-dulwich".to_string()],
            &[(&reqs, "3.13")],
            &HashMap::new(),
        );
        assert!(got.is_empty(), "unexpected leftovers: {got:?}");
    }

    #[test]
    fn leftover_sees_stem_variants() {
        // A stem-satisfied require is wanted: the declared
        // `pygobject` requirement's stem `gobject` matches the RPM
        // require, so it is no leftover.
        let reqs = PythonCheck::parse_requirements(
            "Metadata-Version: 2.1\nRequires-Dist: pygobject\n",
            true,
            "3.13",
        );
        let mut stems = HashMap::new();
        stems.insert("pygobject".to_string(), vec!["gobject".to_string()]);
        let got = PythonCheck::leftover_require_strings(
            &["python3-gobject".to_string()],
            &[(&reqs, "3.13")],
            &stems,
        );
        assert!(got.is_empty(), "unexpected leftovers: {got:?}");
        // Without stems the same require is a leftover.
        let got = PythonCheck::leftover_require_strings(
            &["python3-gobject".to_string()],
            &[(&reqs, "3.13")],
            &HashMap::new(),
        );
        assert_eq!(got, vec!["python3-gobject".to_string()]);
    }

    #[test]
    fn leftover_implementation_name_marker_is_wanted() {
        // mistral-vibe declares `pycparser` under a marker that only
        // excludes PyPy, aarch64 and non-Linux; with
        // `implementation_name` pinned to the linter's CPython
        // environment the marker holds, the requirement is wanted,
        // and the RPM require is no leftover. The reference,
        // evaluating the real environment, stays quiet here too.
        let content = "Metadata-Version: 2.1\nRequires-Dist: pycparser==3.0; (implementation_name != 'PyPy' and platform_machine != 'aarch64') or (implementation_name != 'PyPy' and platform_python_implementation != 'PyPy') or (implementation_name != 'PyPy' and sys_platform != 'linux')\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.13");
        let got = PythonCheck::leftover_require_strings(
            &["python3-pycparser".to_string()],
            &[(&reqs, "3.13")],
            &HashMap::new(),
        );
        assert!(got.is_empty(), "unexpected leftovers: {got:?}");

        // Near miss: the same requirement gated on running under
        // PyPy is not wanted in this environment, so the require
        // stays a leftover.
        let content =
            "Metadata-Version: 2.1\nRequires-Dist: pycparser; implementation_name == \"pypy\"\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.13");
        let got = PythonCheck::leftover_require_strings(
            &["python3-pycparser".to_string()],
            &[(&reqs, "3.13")],
            &HashMap::new(),
        );
        assert_eq!(got, vec!["python3-pycparser".to_string()]);
    }

    #[test]
    fn leftover_extra_markers_are_evaluated_not_skipped() {
        // Emission-path test through `check_requirements_findings`: an
        // extra-gated requirement counts as declared once its extra is
        // requested — the RPM Require is the packager's statement that
        // the extra is enabled. `extra == "test"` no longer fires when
        // the RPM requires it; `extra != "test"` holds already, so the
        // requirement is wanted either way. Deliberate divergence from
        // the reference, which evaluates `extra` as `""` (ledgered in
        // `data/divergences/PythonCheck.toml`); the old behaviour fired
        // on load-bearing Requires for uv-backend wheels (fastmcp-slim,
        // py-key-value-aio).
        let content = "Metadata-Version: 2.1\nRequires-Dist: w6extra; extra == \"test\"\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        let findings = check_requirements_findings(&reqs, &["python3-w6extra"]);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");

        // `extra != "test"` holds, so the requirement is wanted: no leftover.
        let content = "Metadata-Version: 2.1\nRequires-Dist: w6extra; extra != \"test\"\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        let findings = check_requirements_findings(&reqs, &["python3-w6extra"]);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");
    }

    #[test]
    fn leftover_extra_gated_deps_count_as_declared() {
        // R1: a package whose optional dependencies live under extras
        // (fastmcp-slim, py-key-value-aio) declares them in its own
        // METADATA, so an RPM Require for one is backed — not a
        // leftover — even when the shipped code imports the module
        // rather than the distribution (`pyjwt` is imported as `jwt`,
        // `python-multipart` as `multipart`, `opentelemetry-api` as
        // `opentelemetry`, `py-key-value-aio` as `key_value`), which
        // the import suppression cannot prove without the provider in
        // the run. A Require for a distribution declared nowhere in
        // the metadata still fires.
        let content = "Metadata-Version: 2.1\n\
             Requires-Dist: platformdirs\n\
             Requires-Dist: pyjwt; extra == \"azure\"\n\
             Requires-Dist: python-multipart; extra == \"server\"\n\
             Requires-Dist: opentelemetry-api; extra == \"mcp\"\n\
             Requires-Dist: py-key-value-aio; extra == \"server\"\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        let findings = check_requirements_findings(
            &reqs,
            &[
                "python3-platformdirs",
                "python3-pyjwt",
                "python3-python-multipart",
                "python3-opentelemetry-api",
                "python3-py-key-value-aio",
            ],
        );
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");

        // Control: the declared Requires stay, plus one for a
        // distribution declared nowhere in the metadata — only that
        // one fires, as a leftover.
        let findings = check_requirements_findings(
            &reqs,
            &[
                "python3-platformdirs",
                "python3-pyjwt",
                "python3-python-multipart",
                "python3-opentelemetry-api",
                "python3-py-key-value-aio",
                "python3-undeclared",
            ],
        );
        assert_eq!(findings.len(), 1, "unexpected findings: {findings:?}");
        assert_eq!(findings[0].0, "python-leftover-require");
    }

    #[test]
    fn leftover_extra_gated_compound_marker_needs_its_environment() {
        // The extra is requested, but the rest of the marker still has
        // to hold: `python_version >= "3.15" and extra == "client"`
        // does not count on 3.13, where the requirement applies to no
        // install at all — but it counts on 3.15.
        let content = "Metadata-Version: 2.1\nRequires-Dist: beartype>=0.23.0; python_version >= \"3.15\" and extra == \"client\"\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.13");
        let got = PythonCheck::leftover_require_strings(
            &["python3-beartype".to_string()],
            &[(&reqs, "3.13")],
            &HashMap::new(),
        );
        assert_eq!(got, vec!["python3-beartype".to_string()]);
        let got = PythonCheck::leftover_require_strings(
            &["python3-beartype".to_string()],
            &[(&reqs, "3.15")],
            &HashMap::new(),
        );
        assert!(got.is_empty(), "unexpected leftovers: {got:?}");
    }

    #[test]
    fn leftover_semicolon_joined_marker_still_fires() {
        // The egg-info section synthesis stores a `;`-joined remainder
        // verbatim; the reference drops it as InvalidRequirement. The
        // extra half must not make the whole marker hold: a requirement
        // gated on `sys_platform == "win32"` is not declared on Linux
        // even though its `extra == "test"` half would hold with the
        // extra requested.
        let content = "Metadata-Version: 2.1\nRequires-Dist: w6win; sys_platform == \"win32\"; extra == \"test\"\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        let got = PythonCheck::leftover_require_strings(
            &["python3-w6win".to_string()],
            &[(&reqs, "3.12")],
            &HashMap::new(),
        );
        assert_eq!(got, vec!["python3-w6win".to_string()]);
    }

    #[test]
    fn leftover_semicolon_joined_marker_with_true_extra_half_still_fires() {
        // Mirror of `leftover_semicolon_joined_marker_still_fires` for
        // the shape the `;` guard in `marker_holds_leftover` closes:
        // the `extra != "test"` half holds with `extra` bound to `""`,
        // so without the guard the first-matching-key-wins evaluation
        // would count the requirement as declared and stay quiet.
        let content = "Metadata-Version: 2.1\nRequires-Dist: w6win; sys_platform == \"win32\"; extra != \"test\"\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        let got = PythonCheck::leftover_require_strings(
            &["python3-w6win".to_string()],
            &[(&reqs, "3.12")],
            &HashMap::new(),
        );
        assert_eq!(got, vec!["python3-w6win".to_string()]);
    }

    #[test]
    fn extra_names_in_marker_ignores_lookalike_keys() {
        // `myextra` is not the `extra` environment key: a marker
        // gating on it does not make the requirement declared.
        assert!(PythonCheck::extra_names_in_marker("myextra == \"test\"").is_empty());
        assert!(PythonCheck::extra_names_in_marker("\"test\" == myextra").is_empty());
        assert_eq!(
            PythonCheck::extra_names_in_marker("extra == \"test\""),
            vec!["test".to_string()]
        );
        assert_eq!(
            PythonCheck::extra_names_in_marker("\"test\" == extra"),
            vec!["test".to_string()]
        );
    }

    #[test]
    fn leftover_extras_with_version_specifier_match() {
        // `Twisted[tls]>=14.0`: the version specifier follows the closing
        // bracket, so extras must be split on `]` — trimming a trailing
        // `]` left `tls]>=14.0` as the extra and emitted a bogus
        // `python-leftover-require` for `python3-Twisted-tls` (issue #381,
        // e.g. python-TxSNI, python-ldaptor, python-dask-ml).
        let req = PythonCheck::split_marker("Twisted[tls]>=14.0");
        assert_eq!(req.name, "Twisted");
        assert_eq!(req.extras, vec!["tls".to_string()]);

        let content = "Metadata-Version: 2.1\nRequires-Dist: Twisted[tls]>=14.0\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        let findings = check_requirements_findings(&reqs, &["python3-Twisted-tls"]);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");

        // Multiple extras with a version: `dask[array,dataframe]>=2025.1.0`.
        let req = PythonCheck::split_marker("dask[array,dataframe]>=2025.1.0");
        assert_eq!(req.name, "dask");
        assert_eq!(
            req.extras,
            vec!["array".to_string(), "dataframe".to_string()]
        );
        let content = "Metadata-Version: 2.1\nRequires-Dist: dask[array,dataframe]>=2025.1.0\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        let findings = check_requirements_findings(&reqs, &["python3-dask-dataframe"]);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");

        // Unclosed-bracket fallback: `foo[bar` still yields `bar` as extra.
        let req = PythonCheck::split_marker("foo[bar");
        assert_eq!(req.extras, vec!["bar".to_string()]);
    }

    #[test]
    fn marker_boolean_evaluator_handles_parenthesised_operands() {
        // Direct tests for the `and`/`or` evaluator added by this change.
        // Expected values verified against `packaging` with
        // python_version=3.12, os_name=posix. `os_name`/`platform_system`
        // are pinned to the reference's Linux environment, so the cases
        // below are comparable on both sides.
        let cases = [
            ("(python_version >= \"3.9\") or (os_name == \"nt\")", true),
            (
                "(python_version >= \"3.9\") and (os_name == \"posix\")",
                true,
            ),
            (
                "(python_version < \"3.9\") or (python_version > \"4.0\")",
                false,
            ),
            (
                "(python_version >= \"3.9\") and (python_version < \"3.10\")",
                false,
            ),
            ("((python_version >= \"3.9\"))", true),
            ("(python_version >= \"3.9\")", true),
            (
                "(python_version < \"3.0\") or (python_version >= \"3.9\") and (python_version < \"3.13\")",
                true,
            ),
        ];
        for (marker, expected) in cases {
            assert_eq!(
                PythonCheck::eval_marker_expr(marker, "3.12", ""),
                expected,
                "marker: {marker}"
            );
        }
    }

    #[test]
    fn leftover_parenthesised_markers_are_evaluated() {
        // Emission-path test through `check_requirements_findings`: a top-level
        // boolean with parenthesised operands must not be mangled by paren
        // stripping. Both markers hold for python_version 3.12 (verified
        // against `packaging`), so the requirements are wanted and no
        // `python-leftover-require` fires. With the old first/last-char
        // stripping the expression becomes malformed, evaluates false, and
        // a bogus leftover finding is emitted.
        for marker in [
            "(python_version >= \"3.9\") or (os_name == \"nt\")",
            "(python_version >= \"3.9\") and (os_name == \"posix\")",
        ] {
            let content = format!("Metadata-Version: 2.1\nRequires-Dist: w6paren; {marker}\n");
            let reqs = PythonCheck::parse_requirements(&content, true, "3.12");
            let findings = check_requirements_findings(&reqs, &["python3-w6paren"]);
            assert!(
                findings.is_empty(),
                "marker {marker}: unexpected findings: {findings:?}"
            );
        }
    }

    #[test]
    fn leftover_false_parenthesised_marker_still_fires() {
        // The paren fix must not make everything true: a parenthesised
        // marker that genuinely does not hold still yields the leftover.
        let content = "Metadata-Version: 2.1\nRequires-Dist: w6paren; (python_version < \"3.9\") or (python_version > \"4.0\")\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        let findings = check_requirements_findings(&reqs, &["python3-w6paren"]);
        assert_eq!(findings.len(), 1, "unexpected findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-leftover-require");
        assert_eq!(*level, Level::Warning);
        assert!(line.contains("python3-w6paren"), "detail: {line}");
    }

    #[test]
    fn leftover_empty_extra_marker_holds() {
        // `packaging` evaluates markers with `extra == ""`, so
        // `extra == ""` holds and the requirement is wanted: no leftover.
        // The old substitution treated every `extra == "<anything>"` as
        // false, emitting a false `python-leftover-require`. Expected
        // values verified against `packaging.markers`.
        assert!(PythonCheck::marker_holds_leftover("extra == \"\"", "3.12"));
        assert!(!PythonCheck::marker_holds_leftover("extra != \"\"", "3.12"));
        assert!(!PythonCheck::marker_holds_leftover(
            "extra == \"test\"",
            "3.12"
        ));
        assert!(PythonCheck::marker_holds_leftover(
            "extra != \"test\"",
            "3.12"
        ));
        // Emission path: `extra == ""` holds, so no finding.
        let content = "Metadata-Version: 2.1\nRequires-Dist: w6ext; extra == \"\"\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        let findings = check_requirements_findings(&reqs, &["python3-w6ext"]);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");
    }

    #[test]
    fn marker_reversed_python_version_comparisons() {
        // Verified against `packaging`: `"3.10" == python_version`
        // is false on 3.12, and the ordering operators flip
        // rather than falling through to true.
        assert!(!PythonCheck::marker_atom_holds(
            "\"3.10\" == python_version",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"3.12\" == python_version",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"3.10\" != python_version",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"3.10\" < python_version",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "\"3.13\" < python_version",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"3.13\" > python_version",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"3.12\" <= python_version",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"3.12\" >= python_version",
            "3.12",
            ""
        ));
    }

    #[test]
    fn marker_pinned_machine_and_implementation() {
        assert!(PythonCheck::marker_atom_holds(
            "platform_machine == \"x86_64\"",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "platform_machine == \"aarch64\"",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "platform_python_implementation == \"CPython\"",
            "3.12",
            ""
        ));
        // Each pinned key gets its own assertion: the OR form is dominated
        // by its first (true) disjunct, so it would still pass if
        // `platform_python_implementation` were dropped from the
        // implementation entirely.
        assert!(PythonCheck::marker_atom_holds(
            "platform_machine != 'aarch64'",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "platform_python_implementation != 'PyPy'",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "sys_platform != 'linux'",
            "3.12",
            ""
        ));
        // `in` / `not in` on the newly pinned keys.
        assert!(PythonCheck::marker_atom_holds(
            "platform_machine in \"x86_64\"",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "platform_machine in \"aarch64\"",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "platform_machine not in \"aarch64\"",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "platform_python_implementation not in \"CPython PyPy\"",
            "3.12",
            ""
        ));
        // Reversed operands: literal on the left. `==`/`!=` are symmetric.
        // Verified against `packaging`: `"aarch64" == platform_machine` is
        // false on x86_64/CPython.
        assert!(!PythonCheck::marker_atom_holds(
            "\"aarch64\" == platform_machine",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"x86_64\" == platform_machine",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"aarch64\" != platform_machine",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "\"CPython\" != platform_python_implementation",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"PyPy\" != platform_python_implementation",
            "3.12",
            ""
        ));
    }

    #[test]
    fn marker_pinned_implementation_name() {
        // PEP 508 `implementation_name` is `sys.implementation.name`;
        // the linter's environment is CPython, whose value is
        // `cpython` — the same assumption the
        // `platform_python_implementation` pin makes. The reference
        // evaluates the real environment. Each form gets its own
        // assertion so no arm is dominated by another.
        assert!(PythonCheck::marker_atom_holds(
            "implementation_name == \"cpython\"",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "implementation_name != \"PyPy\"",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "implementation_name == \"pypy\"",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "\"PyPy\" != implementation_name",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "implementation_name in \"cpython pypy\"",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "implementation_name not in \"cpython pypy\"",
            "3.12",
            ""
        ));
    }

    #[test]
    fn marker_pinned_linux_environment() {
        // The reference pins `os_name='posix'` and `platform_system='Linux'`
        // (`PythonCheck.py:139-143`); the port only ever runs on Linux.
        // Expected values verified against `packaging` with the reference
        // environment.
        assert!(PythonCheck::marker_atom_holds(
            "os_name == \"posix\"",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "os_name == \"nt\"",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "os_name != \"nt\"",
            "3.12",
            ""
        ));
        assert!(PythonCheck::marker_atom_holds(
            "platform_system == \"Linux\"",
            "3.12",
            ""
        ));
        assert!(!PythonCheck::marker_atom_holds(
            "platform_system == \"Windows\"",
            "3.12",
            ""
        ));
        // The remaining `default_environment()` keys fail closed.
        assert!(!PythonCheck::marker_atom_holds(
            "python_full_version == \"3.12.1\"",
            "3.12",
            ""
        ));
    }

    #[test]
    fn metadata_requires_dist_parses() {
        let content = "Metadata-Version: 2.1\nRequires-Dist: requests>=2.0\nRequires-Dist: foo; python_version < \"3.10\"\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.12");
        assert_eq!(reqs.len(), 2);
        assert_eq!(reqs[0].name, "requests");
    }

    #[test]
    fn extras_produce_name_variants() {
        let content = "requests[security]\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        assert_eq!(reqs[0].extras, vec!["security".to_string()]);
        let names = PythonCheck::module_names(&reqs[0].name, &reqs[0].extras);
        assert!(names.contains(&"requests-security".to_string()));
        assert!(names.contains(&"requests_security".to_string()));
    }

    #[test]
    fn module_names_include_variants() {
        let names = PythonCheck::module_names("foo-bar", &[]);
        assert!(names.contains(&"foo-bar".to_string()));
        assert!(names.contains(&"foo_bar".to_string()));
    }

    fn requirement(name: &str) -> Requirement {
        Requirement {
            name: name.to_string(),
            marker: None,
            extras: Vec::new(),
            specifier: String::new(),
        }
    }

    #[test]
    fn require_satisfied_matches_python3_foo() {
        let req_names = vec!["python3-requests".to_string()];
        assert!(PythonCheck::require_satisfied(
            &req_names,
            &requirement("requests"),
            &[]
        ));
        assert!(!PythonCheck::require_satisfied(
            &req_names,
            &requirement("urllib3"),
            &[]
        ));
    }

    #[test]
    fn require_satisfied_matches_dist() {
        let req_names = vec!["python312dist(requests)".to_string()];
        assert!(PythonCheck::require_satisfied(
            &req_names,
            &requirement("requests"),
            &[]
        ));
    }

    #[test]
    fn require_satisfied_does_not_reexpand_extras_over_stem_variants() {
        // Stem variants arrive pre-expanded with extras; re-expanding
        // extras over them fabricates double-extra names that satisfy
        // nonsense RPM requires.
        let req = Requirement {
            name: "gobject".to_string(),
            marker: None,
            extras: vec!["x".to_string()],
            specifier: String::new(),
        };
        assert!(!PythonCheck::require_satisfied(
            &["python3-gobject-x-x".to_string()],
            &req,
            &["gobject-x".to_string()],
        ));
        assert!(PythonCheck::require_satisfied(
            &["python3-gobject-x".to_string()],
            &req,
            &["gobject-x".to_string()],
        ));
    }

    #[test]
    fn marker_python_version_prefers_dist_info_path() {
        use crate::pkg::dep::DepInfo;
        let abi = DepInfo {
            name: "python(abi)".to_string(),
            flags: 0,
            epoch: None,
            version: Some("3.11".to_string()),
            release: None,
        };
        let check = PythonCheck::new(&Config::default());
        // dist-info path beats both the default and a python(abi) require.
        let version = check.marker_python_version(
            &[abi],
            "/usr/lib/python3.13/site-packages/foo-1.0.dist-info/METADATA",
        );
        assert_eq!(version, "3.13");
    }

    #[test]
    fn marker_python_version_falls_back_to_abi_require() {
        use crate::pkg::dep::DepInfo;
        let abi = DepInfo {
            name: "python(abi)".to_string(),
            flags: 0,
            epoch: None,
            version: Some("3.11".to_string()),
            release: None,
        };
        let check = PythonCheck::new(&Config::default());
        let version = check.marker_python_version(&[abi], "/somewhere/foo-1.0.dist-info/METADATA");
        assert_eq!(version, "3.11");
    }

    #[test]
    fn marker_python_version_defaults() {
        let check = PythonCheck::new(&Config::default());
        let version = check.marker_python_version(&[], "/somewhere/foo-1.0.dist-info/METADATA");
        // Literal, not the constant: changing DEFAULT_PYTHON must fail.
        assert_eq!(version, "3.12");
    }

    #[test]
    fn marker_python_version_honors_configured_default() {
        // Built on the shipped config rather than `Config::default()`: the
        // empty value there is the branch production actually takes, and the
        // override must win over it.
        let mut config = crate::config::load_bundled();
        config.configuration.insert(
            "PythonDefaultVersion".to_string(),
            toml::Value::String("3.9".to_string()),
        );
        let check = PythonCheck::new(&config);
        let version = check.marker_python_version(&[], "/somewhere/foo-1.0.dist-info/METADATA");
        assert_eq!(version, "3.9");
    }

    #[test]
    fn shipped_config_empty_python_default_version_falls_back_to_312() {
        // Pins the branch production actually takes: the shipped
        // `configdefaults.toml` leaves `PythonDefaultVersion = ""`, so the
        // empty-string filter in `new` fires and the hardcoded default
        // applies.
        let config = crate::config::load_bundled();
        assert_eq!(
            config
                .configuration
                .get("PythonDefaultVersion")
                .and_then(toml::Value::as_str),
            Some(""),
            "shipped configdefaults.toml must leave PythonDefaultVersion empty"
        );
        let check = PythonCheck::new(&config);
        // Literal, not the constant: changing DEFAULT_PYTHON must fail.
        assert_eq!(check.default_python, "3.12");
    }

    #[test]
    fn configured_python_version_drives_marker_evaluation_through_check_binary() {
        use crate::color::Color;
        use std::sync::atomic::{AtomicU64, Ordering};

        static SEQ: AtomicU64 = AtomicU64::new(0);

        // Gated on `python_version < "3.10"`: holds at 3.9, not at 3.11.
        // The requires.txt lives outside any versioned sitelib path so the
        // configured default — not a path-embedded version — decides, and
        // the emission runs through the real `check_binary` path.
        let content = "unavailable-dep; python_version < \"3.10\"\n";
        for (version, expect_finding) in [("3.9", true), ("3.11", false)] {
            let mut config = crate::config::load_bundled();
            config.configuration.insert(
                "PythonDefaultVersion".to_string(),
                toml::Value::String(version.to_string()),
            );
            let mut check = PythonCheck::new(&config);

            let mut pkg = fixture_pkg_with_requires(&[]);
            pkg.requires = Vec::new();
            let n = SEQ.fetch_add(1, Ordering::SeqCst);
            let rel = format!("cfgtest-{n}/somelib-1.0.egg-info/requires.txt");
            let disk = pkg.dir_name().join(&rel);
            std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
            std::fs::write(&disk, content).expect("test requires.txt");
            let mut pf = pkg.files[0].clone();
            pf.name = format!("/{rel}");
            pf.path = disk.to_string_lossy().into_owned();
            pkg.files.push(pf);

            let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
            check.check_binary(&pkg, &config, &mut out);
            let levels = out.result_levels().to_vec();
            let findings: Vec<_> = out
                .results()
                .iter()
                .zip(levels)
                .filter(|((name, _), _)| name == "python-missing-require")
                .map(|((name, line), level)| (name.clone(), level, line.clone()))
                .collect();
            if expect_finding {
                assert_eq!(findings.len(), 1, "results: {:?}", out.results());
                let (name, level, line) = &findings[0];
                assert_eq!(name, "python-missing-require");
                assert_eq!(*level, Level::Warning);
                assert_eq!(
                    line,
                    "python-test.noarch: W: python-missing-require unavailable-dep"
                );
            } else {
                assert!(findings.is_empty(), "results: {:?}", out.results());
            }
            std::fs::remove_dir_all(pkg.dir_name().join(format!("cfgtest-{n}"))).ok();
        }
    }

    #[test]
    fn warn_path_doc_matches() {
        let (re, _) = &PythonCheck::warn_paths()[0];
        assert!(is_match(re, "/usr/lib/python3.12/site-packages/foo/doc"));
    }

    #[test]
    fn err_path_tests_matches() {
        let (re, _) = &PythonCheck::err_paths()[0];
        assert!(is_match(re, "/usr/lib64/python3.12/site-packages/tests"));
    }

    fn pyc_multiple_version_lines(names: &[&str]) -> Vec<String> {
        use crate::color::Color;
        use crate::pkg::pkgfile::PkgFile;
        let config = Config::default();
        let mut check = PythonCheck::new(&config);
        let mut pkg = fixture_pkg_with_requires(&[]);
        pkg.files = names
            .iter()
            .map(|n| PkgFile {
                name: n.to_string(),
                ..Default::default()
            })
            .collect();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_binary(&pkg, &config, &mut out);
        out.results()
            .iter()
            .filter(|(name, _)| name == "python-pyc-multiple-versions")
            .map(|(_, line)| line.clone())
            .collect()
    }

    #[test]
    fn pyc_multiple_versions_doc_tree_pyc_ignored() {
        // The python314-mypy shape: a docs-build cache compiled under
        // the build host interpreter sits in the docs tree ahead of the
        // package's own site-packages bytecode. The doc file must
        // neither fire nor set the expectation the site files are
        // judged against.
        let got = pyc_multiple_version_lines(&[
            "/usr/share/doc/packages/python314-mypy/docs/source/__pycache__/html_builder.cpython-313.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-314.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/api.cpython-314.pyc",
        ]);
        assert!(got.is_empty(), "unexpected findings: {got:?}");
    }

    #[test]
    fn pyc_multiple_versions_site_first_doc_last_ignored() {
        // Order-neutral: a site-packages file sets the expectation
        // first and a doc-tree cache after it neither sets nor
        // breaks it, so the mixed pair stays silent.
        let got = pyc_multiple_version_lines(&[
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-314.pyc",
            "/usr/share/doc/packages/python314-mypy/docs/source/__pycache__/html_builder.cpython-313.pyc",
        ]);
        assert!(got.is_empty(), "unexpected findings: {got:?}");
    }

    #[test]
    fn pyc_multiple_versions_doc_first_site_last_ignored() {
        // Order-neutral: a doc-tree cache first never sets an
        // expectation, so a site-packages file after it stands
        // alone and the mixed pair stays silent.
        let got = pyc_multiple_version_lines(&[
            "/usr/share/doc/packages/python314-mypy/docs/source/__pycache__/html_builder.cpython-313.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-314.pyc",
        ]);
        assert!(got.is_empty(), "unexpected findings: {got:?}");
    }

    #[test]
    fn pyc_multiple_versions_doc_only_mixed_ignored() {
        // Doc-tree files alone never set an expectation, so mixed
        // doc-tree versions stay silent with no site file present.
        let got = pyc_multiple_version_lines(&[
            "/usr/share/doc/packages/python314-mypy/docs/source/__pycache__/html_builder.cpython-313.pyc",
            "/usr/share/doc/packages/python314-mypy/docs/source/__pycache__/api.cpython-314.pyc",
        ]);
        assert!(got.is_empty(), "unexpected findings: {got:?}");
    }

    #[test]
    fn pyc_multiple_versions_site_packages_mismatch_still_fires() {
        let got = pyc_multiple_version_lines(&[
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-314.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/api.cpython-313.pyc",
        ]);
        assert_eq!(
            got,
            vec![
                "python-test.noarch: W: python-pyc-multiple-versions expected: 314 /usr/lib/python3.14/site-packages/mypy/__pycache__/api.cpython-313.pyc"
                    .to_string()
            ]
        );
    }

    #[test]
    fn pyc_multiple_versions_site_packages_mismatch_reversed_and_doc_interleaved_still_fires() {
        // Firing side is order-pinned too: with the site files in
        // reversed order the first site file sets the expectation
        // and the second is reported, and a doc-tree file
        // interleaved either side neither sets nor breaks it, so
        // all three shapes report the same line.
        let expected = "python-test.noarch: W: python-pyc-multiple-versions expected: 313 /usr/lib/python3.14/site-packages/mypy/__pycache__/api.cpython-314.pyc"
            .to_string();
        let got = pyc_multiple_version_lines(&[
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-313.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/api.cpython-314.pyc",
        ]);
        assert_eq!(got, vec![expected.clone()]);
        let got = pyc_multiple_version_lines(&[
            "/usr/share/doc/packages/python314-mypy/docs/source/__pycache__/html_builder.cpython-313.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-313.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/api.cpython-314.pyc",
        ]);
        assert_eq!(got, vec![expected.clone()]);
        let got = pyc_multiple_version_lines(&[
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-313.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/api.cpython-314.pyc",
            "/usr/share/doc/packages/python314-mypy/docs/source/__pycache__/html_builder.cpython-313.pyc",
        ]);
        assert_eq!(got, vec![expected.clone()]);
        // A doc file whose version differs from the expectation
        // neither sets it (doc-first) nor breaks it (interleaved):
        // both shapes report the same line, which they would not if
        // the doc file took part in the expectation logic.
        let got = pyc_multiple_version_lines(&[
            "/usr/share/doc/packages/python314-mypy/docs/source/__pycache__/html_builder.cpython-314.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-313.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/api.cpython-314.pyc",
        ]);
        assert_eq!(got, vec![expected.clone()]);
        let got = pyc_multiple_version_lines(&[
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-313.pyc",
            "/usr/share/doc/packages/python314-mypy/docs/source/__pycache__/html_builder.cpython-314.pyc",
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/api.cpython-314.pyc",
        ]);
        assert_eq!(got, vec![expected]);
    }

    #[test]
    fn pyc_multiple_versions_doc_prefix_is_exact() {
        // Only the doc directory itself is exempt: a sibling directory
        // merely starting with `doc` keeps firing.
        let got = pyc_multiple_version_lines(&[
            "/usr/lib/python3.14/site-packages/mypy/__pycache__/__init__.cpython-314.pyc",
            "/usr/share/docfoo/pkg/__pycache__/x.cpython-313.pyc",
        ]);
        assert_eq!(got.len(), 1, "unexpected findings: {got:?}");
    }

    fn fixture_pkg_with_requires(req_names: &[&str]) -> Pkg {
        let rpm = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let mut pkg = Pkg::open(&rpm, &std::env::temp_dir(), true).expect("open fixture pkg");
        pkg.name = "python-test".to_string();
        pkg.arch = "noarch".to_string();
        pkg.req_names = req_names.iter().map(|s| s.to_string()).collect();
        pkg
    }

    fn check_requirements_findings(
        reqs: &[Requirement],
        req_names: &[&str],
    ) -> Vec<(String, Level, String)> {
        use crate::color::Color;
        let pkg = fixture_pkg_with_requires(req_names);
        let config = Config::default();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let check = PythonCheck::new(&config);
        // The single-dist-info flow of `check_binary`: missing inline,
        // leftover over this dist-info alone, emitted unsuppressed.
        check.check_missing_requirements(&pkg, &mut out, reqs, "3.12", &[], "");
        for req in PythonCheck::leftover_require_strings(
            &pkg.req_names,
            &[(reqs, "3.12")],
            &HashMap::new(),
        ) {
            add_info(
                &mut out,
                Level::Warning,
                &pkg,
                "python-leftover-require",
                &[&req],
            );
        }
        let levels = out.result_levels().to_vec();
        out.results()
            .iter()
            .zip(levels)
            .map(|((name, line), level)| (name.clone(), level, line.clone()))
            .collect()
    }

    fn config_with_stems(pairs: &[(&str, &[&str])]) -> Config {
        let mut config = Config::default();
        let entries: Vec<toml::Value> = pairs
            .iter()
            .map(|(module, stems)| {
                let mut table = toml::Table::new();
                table.insert(
                    "module".to_string(),
                    toml::Value::String(module.to_string()),
                );
                table.insert(
                    "stems".to_string(),
                    toml::Value::Array(
                        stems
                            .iter()
                            .map(|s| toml::Value::String(s.to_string()))
                            .collect(),
                    ),
                );
                toml::Value::Table(table)
            })
            .collect();
        config
            .configuration
            .insert("PythonModuleStems".to_string(), toml::Value::Array(entries));
        config
    }

    fn missing_require_findings_with_config(
        reqs: &[Requirement],
        req_names: &[&str],
        config: &Config,
    ) -> Vec<(String, Level, String)> {
        use crate::color::Color;
        let pkg = fixture_pkg_with_requires(req_names);
        let mut out = Filter::new(config, Color::for_tty(false)).unwrap();
        let check = PythonCheck::new(config);
        check.check_missing_requirements(&pkg, &mut out, reqs, "3.12", &[], "");
        let levels = out.result_levels().to_vec();
        out.results()
            .iter()
            .zip(levels)
            .filter(|((name, _), _)| name == "python-missing-require")
            .map(|((name, line), level)| (name.clone(), level, line.clone()))
            .collect()
    }

    #[test]
    fn stem_table_satisfies_declared_requirement() {
        // The shipped SUSE equivalence: a package declaring `pygobject`
        // that Requires `python3-gobject` no longer warns.
        let config = config_with_stems(&[("pygobject", &["gobject"])]);
        let reqs = PythonCheck::parse_requirements("pygobject\n", false, "3.12");
        for req_names in [
            vec!["python3-gobject"],
            vec!["python3.13dist(gobject)"],
            // Bare `python-<stem>` behaves like bare `python-<name>`:
            // unflavoured, not missing.
            vec!["python-gobject"],
        ] {
            let findings = missing_require_findings_with_config(&reqs, &req_names, &config);
            assert!(findings.is_empty(), "req_names {req_names:?}: {findings:?}");
        }
    }

    #[test]
    fn stem_bare_require_is_unflavoured_not_missing() {
        // A bare `python-<stem>` Require behaves like bare
        // `python-<name>`: the requirement is carried but unflavoured,
        // so the finding is `python-unflavoured-require`, never silence
        // and never `python-missing-require`. This pins the stem
        // variants reaching `classify_matches`, not just the regex.
        use crate::color::Color;
        let config = config_with_stems(&[("pygobject", &["gobject"])]);
        let mut pkg = fixture_pkg_with_requires(&["python-gobject"]);
        // `classify_matches` reads the parsed requires, not `req_names`.
        pkg.requires = vec![dep("python-gobject", 0, None)];
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let check = PythonCheck::new(&config);
        let reqs = PythonCheck::parse_requirements("pygobject\n", false, "3.12");
        check.check_missing_requirements(&pkg, &mut out, &reqs, "3.12", &[], "");
        let levels = out.result_levels().to_vec();
        let names: Vec<String> = out
            .results()
            .iter()
            .zip(levels)
            .map(|((name, _), _)| name.clone())
            .collect();
        assert_eq!(names, vec!["python-unflavoured-require".to_string()]);
    }

    #[test]
    fn stem_table_key_is_case_and_separator_insensitive() {
        let config = config_with_stems(&[("pygobject", &["gobject"]), ("pyqt5-sip", &["qt5-sip"])]);
        // Capitalised declaration matches the lowercase table key.
        let reqs = PythonCheck::parse_requirements("PyGObject\n", false, "3.12");
        assert!(
            missing_require_findings_with_config(&reqs, &["python3-gobject"], &config).is_empty()
        );
        // Underscore declaration matches the dashed table key.
        let reqs = PythonCheck::parse_requirements("pyqt5_sip\n", false, "3.12");
        assert!(
            missing_require_findings_with_config(&reqs, &["python3-qt5-sip"], &config).is_empty()
        );
    }

    #[test]
    fn stem_table_does_not_generalise_to_unlisted_names() {
        // No generic affix rule ships with the table: an unlisted
        // `py`-prefixed name is NOT satisfied by its stripped form,
        // and a different distribution sharing the stem prefix still
        // fires. The table alone, with no matching Require, silences
        // nothing.
        let config = config_with_stems(&[("pygobject", &["gobject"])]);
        for (declared, req_names) in [
            ("pyfoo\n", vec!["python3-foo"]),
            ("pygobject\n", vec!["python3-gobject2"]),
            ("pygobject\n", vec![]),
        ] {
            let reqs = PythonCheck::parse_requirements(declared, false, "3.12");
            let findings = missing_require_findings_with_config(&reqs, &req_names, &config);
            assert_eq!(
                findings.len(),
                1,
                "declared {declared:?} req_names {req_names:?}: {findings:?}"
            );
        }
    }

    #[test]
    fn stem_table_parsing_skips_malformed_entries() {
        let mut config = Config::default();
        let mut good = toml::Table::new();
        good.insert(
            "module".to_string(),
            toml::Value::String("pygobject".to_string()),
        );
        good.insert(
            "stems".to_string(),
            toml::Value::Array(vec![toml::Value::String("gobject".to_string())]),
        );
        let mut no_stems = toml::Table::new();
        no_stems.insert(
            "module".to_string(),
            toml::Value::String("pyqt5".to_string()),
        );
        let mut no_module = toml::Table::new();
        no_module.insert(
            "stems".to_string(),
            toml::Value::Array(vec![toml::Value::String("qt5".to_string())]),
        );
        let mut mixed = toml::Table::new();
        mixed.insert(
            "module".to_string(),
            toml::Value::String("pyusb".to_string()),
        );
        mixed.insert(
            "stems".to_string(),
            toml::Value::Array(vec![
                toml::Value::String("usb".to_string()),
                toml::Value::Integer(42),
            ]),
        );
        config.configuration.insert(
            "PythonModuleStems".to_string(),
            toml::Value::Array(vec![
                toml::Value::Table(good),
                toml::Value::Table(no_stems),
                toml::Value::Table(no_module),
                toml::Value::Table(mixed),
                toml::Value::String("not-a-table".to_string()),
            ]),
        );
        let check = PythonCheck::new(&config);
        assert_eq!(check.module_stems.len(), 2);
        assert_eq!(
            check.module_stems.get("pygobject").map(Vec::as_slice),
            Some(["gobject".to_string()].as_slice())
        );
        // Non-string stem elements are skipped, the valid one kept.
        assert_eq!(
            check.module_stems.get("pyusb").map(Vec::as_slice),
            Some(["usb".to_string()].as_slice())
        );
    }

    #[test]
    fn stem_key_delegates_to_pep503() {
        // Dotted and multi-separator module rows must resolve under
        // the same canonical key the declared-name comparison uses,
        // or the row misses the lookup while the declared name matches.
        let mut config = Config::default();
        let mut dotted = toml::Table::new();
        dotted.insert(
            "module".to_string(),
            toml::Value::String("PyQt5.Sip".to_string()),
        );
        dotted.insert(
            "stems".to_string(),
            toml::Value::Array(vec![toml::Value::String("sip".to_string())]),
        );
        let mut multi = toml::Table::new();
        multi.insert(
            "module".to_string(),
            toml::Value::String("foo__bar".to_string()),
        );
        multi.insert(
            "stems".to_string(),
            toml::Value::Array(vec![toml::Value::String("foobar".to_string())]),
        );
        config.configuration.insert(
            "PythonModuleStems".to_string(),
            toml::Value::Array(vec![toml::Value::Table(dotted), toml::Value::Table(multi)]),
        );
        let check = PythonCheck::new(&config);
        assert_eq!(
            check.module_stems.get("pyqt5-sip").map(Vec::as_slice),
            Some(["sip".to_string()].as_slice())
        );
        assert_eq!(
            check.module_stems.get("foo-bar").map(Vec::as_slice),
            Some(["foobar".to_string()].as_slice())
        );
        assert!(
            check
                .stem_variants("pyqt5-sip", &[])
                .contains(&"sip".to_string())
        );
    }

    #[test]
    fn stem_table_duplicate_keys_merge_and_empty_stems_drop() {
        // A later row under the same module key extends the earlier
        // list instead of silently dropping it, and empty-string
        // stems are dropped (a row of only empty stems is skipped).
        let mut config = Config::default();
        let mut first = toml::Table::new();
        first.insert("module".to_string(), toml::Value::String("foo".to_string()));
        first.insert(
            "stems".to_string(),
            toml::Value::Array(vec![
                toml::Value::String("a".to_string()),
                toml::Value::String("".to_string()),
            ]),
        );
        let mut second = toml::Table::new();
        second.insert("module".to_string(), toml::Value::String("foo".to_string()));
        second.insert(
            "stems".to_string(),
            toml::Value::Array(vec![toml::Value::String("b".to_string())]),
        );
        let mut empty_only = toml::Table::new();
        empty_only.insert("module".to_string(), toml::Value::String("bar".to_string()));
        empty_only.insert(
            "stems".to_string(),
            toml::Value::Array(vec![toml::Value::String("".to_string())]),
        );
        config.configuration.insert(
            "PythonModuleStems".to_string(),
            toml::Value::Array(vec![
                toml::Value::Table(first),
                toml::Value::Table(second),
                toml::Value::Table(empty_only),
            ]),
        );
        let check = PythonCheck::new(&config);
        assert_eq!(
            check.module_stems.get("foo").map(Vec::as_slice),
            Some(["a".to_string(), "b".to_string()].as_slice())
        );
        assert!(!check.module_stems.contains_key("bar"));
    }

    #[test]
    fn stem_table_absent_is_empty() {
        let check = PythonCheck::new(&Config::default());
        assert!(check.module_stems.is_empty());
    }

    #[test]
    fn missing_require_pins_name_level_and_detail() {
        // Positive control for the helper: an unsatisfied requirement emits
        // `python-missing-require` at Warning (the reference emits `W` too).
        // The helper now returns the level, so this pins it structurally
        // (plusky's #119 review nit) instead of relying on `is_empty()`.
        let content = "w6missing\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        let findings = check_requirements_findings(&reqs, &[]);
        assert_eq!(findings.len(), 1, "expected one finding: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-missing-require");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python-test.noarch: W: python-missing-require w6missing"
        );
    }

    #[test]
    fn leftover_require_pins_name_level_and_detail() {
        // The #119 nit's other half: `python-leftover-require` also had
        // no level pin. An RPM-level requirement with no matching
        // requires.txt entry fires at Warning. (One satisfied requirement
        // is needed: the check returns early when reqs is empty.)
        let reqs = PythonCheck::parse_requirements("w6satisfied\n", false, "3.12");
        let findings =
            check_requirements_findings(&reqs, &["python3-w6satisfied", "python3-w6leftover"]);
        assert_eq!(findings.len(), 1, "expected one finding: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-leftover-require");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python-test.noarch: W: python-leftover-require python3-w6leftover"
        );
    }

    fn dep(name: &str, flags: u32, version: Option<&str>) -> crate::pkg::dep::DepInfo {
        crate::pkg::dep::DepInfo {
            name: name.to_string(),
            flags,
            epoch: None,
            version: version.map(str::to_string),
            release: None,
        }
    }

    /// Run `check_missing_requirements` over a fixture package the
    /// closure customises (requires / provides / source), returning
    /// every finding as (name, level, line).
    fn findings_with_pkg(
        reqs: &[Requirement],
        mutate: impl FnOnce(&mut Pkg),
    ) -> Vec<(String, Level, String)> {
        use crate::color::Color;
        let rpm = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let mut pkg = Pkg::open(&rpm, &std::env::temp_dir(), true).expect("open fixture pkg");
        pkg.name = "python-test".to_string();
        pkg.arch = "noarch".to_string();
        mutate(&mut pkg);
        let config = Config::default();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let check = PythonCheck::new(&config);
        check.check_missing_requirements(&pkg, &mut out, reqs, "3.13", &[], "");
        let levels = out.result_levels().to_vec();
        out.results()
            .iter()
            .zip(levels)
            .map(|((name, line), level)| (name.clone(), level, line.clone()))
            .collect()
    }

    fn tags_of(findings: &[(String, Level, String)]) -> Vec<&str> {
        findings.iter().map(|(n, _, _)| n.as_str()).collect()
    }

    #[test]
    fn own_dist_provides_satisfy_requirements() {
        // #1024 §3.1: python313-ua-parser requires
        // `ua-parser-builtins` (Requires-Dist of its own dist) and
        // provides it itself as `python3.13dist(ua-parser-builtins)`.
        // The reference ignores own Provides and warns on the package
        // itself; the provide satisfies here.
        let reqs = PythonCheck::parse_requirements("ua-parser-builtins\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = Vec::new();
            pkg.requires = Vec::new();
            pkg.provides = vec![dep(
                "python3.13dist(ua-parser-builtins)",
                crate::pkg::dep::RPMSENSE_EQUAL,
                Some("0.18.2"),
            )];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    /// Run `check_missing_requirements` with an explicit shipped set:
    /// (PEP 503 name, tree key) pairs plus the declaring tree key.
    fn missing_findings_shipped(
        reqs: &[Requirement],
        req_names: &[&str],
        shipped: &[(&str, &str)],
        tree: &str,
    ) -> Vec<(String, Level, String)> {
        use crate::color::Color;
        let pkg = fixture_pkg_with_requires(req_names);
        let config = Config::default();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let check = PythonCheck::new(&config);
        let shipped: Vec<(String, String)> = shipped
            .iter()
            .map(|(n, t)| (n.to_string(), t.to_string()))
            .collect();
        check.check_missing_requirements(&pkg, &mut out, reqs, "3.13", &shipped, tree);
        let levels = out.result_levels().to_vec();
        out.results()
            .iter()
            .zip(levels)
            .map(|((name, line), level)| (name.clone(), level, line.clone()))
            .collect()
    }

    #[test]
    fn missing_require_pep503_dot_named_require_satisfies() {
        // PEP 503: `-`, `_` and `.` are the same separator in a
        // distribution name. openSUSE package names keep the dot
        // (`python3-jaraco.classes`) while the metadata declares the
        // dash form (`jaraco-classes`); the require regex's raw
        // `-`/`_` variants cannot express the equivalence.
        let reqs = PythonCheck::parse_requirements("jaraco-classes\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3-jaraco.classes".to_string()];
            pkg.requires = vec![dep("python3-jaraco.classes", 0, None)];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn missing_require_pep503_versioned_dot_require_satisfies() {
        // The matrix-synapse shape: `python313-zope.interface` for
        // the declared `zope-interface`.
        let reqs = PythonCheck::parse_requirements("zope-interface\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python313-zope.interface".to_string()];
            pkg.requires = vec![dep("python313-zope.interface", 0, None)];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn missing_require_pep503_dot_named_declaration_satisfies() {
        // The mirror image: the metadata itself carries the dot
        // (`straight.plugin`) and the RPM Require the dash form.
        let reqs = PythonCheck::parse_requirements("straight.plugin\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3-straight-plugin".to_string()];
            pkg.requires = vec![dep("python3-straight-plugin", 0, None)];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn missing_require_pep503_namespace_near_miss_still_fires() {
        // Canonicalisation equates separators, not names: a different
        // distribution under the same namespace project does not
        // satisfy the declared one.
        let reqs = PythonCheck::parse_requirements("jaraco-classes\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3-jaraco.context".to_string()];
            pkg.requires = vec![dep("python3-jaraco.context", 0, None)];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(findings[0].0, "python-missing-require");
    }

    #[test]
    fn missing_require_pep503_floor_transfer_keyring_rows_fire() {
        // The keyring-pass transfer: the metadata declares
        // `jaraco-classes` with a floor, carried by an unversioned RPM
        // Require naming it canonically (`python3-jaraco.classes`), so
        // the floor tag fires for those rows once canonicalisation
        // applies -- a real metadata/RPM disagreement the
        // misclassification was hiding.
        let reqs = PythonCheck::parse_requirements("jaraco-classes>=3.2.3\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3-jaraco.classes".to_string()];
            pkg.requires = vec![dep("python3-jaraco.classes", 0, None)];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-require-unversioned-despite-metadata-floor");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python-test.noarch: W: python-require-unversioned-despite-metadata-floor jaraco-classes metadata-floor 3.2.3 rpm-floor unversioned"
        );
    }

    #[test]
    fn missing_require_pep503_unflavoured_require_is_bare_only() {
        // A canonically matching but unflavoured Require routes to
        // the unflavoured arm, not the satisfied one.
        let reqs = PythonCheck::parse_requirements("zope-interface\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python-zope.interface".to_string()];
            pkg.requires = vec![dep("python-zope.interface", 0, None)];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(findings[0].0, "python-unflavoured-require");
    }

    #[test]
    fn own_dist_provide_pep503_inner_satisfies() {
        // The own-Provides credit compares canonically too: the
        // generator writes the metadata name into the capability,
        // whose spelling may use the other separator.
        let reqs = PythonCheck::parse_requirements("jaraco-text\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = Vec::new();
            pkg.requires = Vec::new();
            pkg.provides = vec![dep(
                "python3.13dist(jaraco.text)",
                crate::pkg::dep::RPMSENSE_EQUAL,
                Some("3.0.0"),
            )];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn floor_pep503_named_require_carries_the_floor_check() {
        // A Require recognised only through the canonical comparison
        // is also the branch the floor tags judge: unversioned, it
        // fires the unversioned tag instead of the missing one.
        let reqs = PythonCheck::parse_requirements("zope-interface>=5.0\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python313-zope.interface".to_string()];
            pkg.requires = vec![dep("python313-zope.interface", 0, None)];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(
            findings[0].0,
            "python-require-unversioned-despite-metadata-floor"
        );
    }

    #[test]
    fn missing_require_coshipped_dist_in_same_tree_satisfies() {
        // The setuptools shape: the outer dist-info declares
        // requirements on distributions vendored under its own
        // `_vendor` tree; the vendored dist-infos ship in the same
        // Python tree but generate no `python3.Xdist()` Provides.
        let reqs = PythonCheck::parse_requirements("zipp\n", false, "3.13");
        let findings = missing_findings_shipped(
            &reqs,
            &[],
            &[("zipp", "usr/lib/python3.13")],
            "usr/lib/python3.13",
        );
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn missing_require_coshipped_dist_in_other_tree_still_fires() {
        // The credit is tree-scoped: a same-named dist-info in a
        // different interpreter's tree does not prove the declaring
        // tree can import it.
        let reqs = PythonCheck::parse_requirements("zipp\n", false, "3.13");
        let findings = missing_findings_shipped(
            &reqs,
            &[],
            &[("zipp", "usr/lib/python3.11")],
            "usr/lib/python3.13",
        );
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(findings[0].0, "python-missing-require");
    }

    #[test]
    fn missing_require_coshipped_other_dist_still_fires() {
        // A co-shipped distribution with a different name proves
        // nothing about the declared one.
        let reqs = PythonCheck::parse_requirements("jaraco-classes\n", false, "3.13");
        let findings = missing_findings_shipped(
            &reqs,
            &[],
            &[("jaraco-context", "usr/lib/python3.13")],
            "usr/lib/python3.13",
        );
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(findings[0].0, "python-missing-require");
    }

    #[test]
    fn python_tree_key_scopes() {
        // Vendored and outer dist-infos of one tree share a key.
        assert_eq!(
            PythonCheck::python_tree_key(
                "usr/lib/python3.13/site-packages/setuptools/_vendor/zipp-3.20.dist-info"
            ),
            "usr/lib/python3.13"
        );
        assert_eq!(
            PythonCheck::python_tree_key(
                "usr/lib/python3.13/site-packages/setuptools-80.9.0.dist-info"
            ),
            "usr/lib/python3.13"
        );
        // A bundled tree outside the site-packages layout keys by its
        // interpreter component (the rpmlint-mini shape).
        assert_eq!(
            PythonCheck::python_tree_key(
                "opt/testing/lib/python3.13/site-packages/pybeam-0.8.1.dist-info"
            ),
            "opt/testing/lib/python3.13"
        );
        assert_eq!(
            PythonCheck::python_tree_key("opt/testing/lib/python3.13/rpmlint-2.10.0.dist-info"),
            "opt/testing/lib/python3.13"
        );
        // Different interpreters are different trees.
        assert_ne!(
            PythonCheck::python_tree_key("usr/lib/python3.11/site-packages/zipp-3.20.dist-info"),
            PythonCheck::python_tree_key("usr/lib/python3.13/site-packages/zipp-3.20.dist-info")
        );
        // No Python component at all: the directory is its own tree.
        assert_eq!(
            PythonCheck::python_tree_key("usr/share/doc/foo-1.0.dist-info"),
            "usr/share/doc/foo-1.0.dist-info"
        );
    }

    #[test]
    fn coshipped_vendored_dist_satisfies_through_check_binary() {
        use crate::color::Color;
        use std::sync::atomic::{AtomicU64, Ordering};

        static SEQ: AtomicU64 = AtomicU64::new(0);
        let n = SEQ.fetch_add(1, Ordering::SeqCst);

        // The outer distribution declares a requirement on a
        // distribution vendored beneath it; both dist-infos ship in
        // the package and the vendored one generates no
        // `python3.Xdist()` Provide. Same tree: satisfied. A
        // different interpreter's tree: still missing.
        let outer =
            "Metadata-Version: 2.1\nName: outer\nVersion: 1.0\nRequires-Dist: vendored-dep\n";
        let vendored = "Metadata-Version: 2.1\nName: vendored-dep\nVersion: 2.0\n";
        for (vendored_tree, expect_finding) in [("python3.13", false), ("python3.11", true)] {
            let config = Config::default();
            let mut check = PythonCheck::new(&config);
            let mut pkg = fixture_pkg_with_requires(&[]);
            pkg.requires = Vec::new();
            pkg.provides = Vec::new();
            let root = format!("coship-{n}-{vendored_tree}");
            let files = [
                (
                    format!("{root}/usr/lib/python3.13/site-packages/outer-1.0.dist-info/METADATA"),
                    outer,
                ),
                (
                    format!(
                        "{root}/usr/lib/{vendored_tree}/site-packages/vendored_dep-2.0.dist-info/METADATA"
                    ),
                    vendored,
                ),
            ];
            for (rel, content) in &files {
                let disk = pkg.dir_name().join(rel);
                std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
                std::fs::write(&disk, content).expect("test METADATA");
                let mut pf = pkg.files[0].clone();
                pf.name = format!("/{rel}");
                pf.path = disk.to_string_lossy().into_owned();
                pkg.files.push(pf);
            }
            let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
            check.check_binary(&pkg, &config, &mut out);
            let missing: Vec<_> = out
                .results()
                .iter()
                .filter(|(name, _)| name == "python-missing-require")
                .collect();
            if expect_finding {
                assert_eq!(missing.len(), 1, "results: {:?}", out.results());
            } else {
                assert!(missing.is_empty(), "results: {:?}", out.results());
            }
            std::fs::remove_dir_all(pkg.dir_name().join(&root)).ok();
        }
    }

    #[test]
    fn coshipped_egg_info_dist_satisfies_through_check_binary() {
        use crate::color::Color;
        use std::sync::atomic::{AtomicU64, Ordering};

        static SEQ: AtomicU64 = AtomicU64::new(0);
        let n = SEQ.fetch_add(1, Ordering::SeqCst);

        // The same co-shipped credit as the dist-info case, with the
        // satisfying distribution discovered via egg-info: the outer
        // distribution declares a requirement on a distribution that
        // ships only as an egg-info directory (no dist-info, no
        // `python3.Xdist()` Provide). Same tree: satisfied. A
        // different interpreter's tree: still missing.
        let outer =
            "Metadata-Version: 2.1\nName: outer\nVersion: 1.0\nRequires-Dist: vendored-dep\n";
        for (vendored_tree, expect_finding) in [("python3.13", false), ("python3.11", true)] {
            let config = Config::default();
            let mut check = PythonCheck::new(&config);
            let mut pkg = fixture_pkg_with_requires(&[]);
            pkg.requires = Vec::new();
            pkg.provides = Vec::new();
            let root = format!("coship-egg-{n}-{vendored_tree}");
            let files = [
                (
                    format!("{root}/usr/lib/python3.13/site-packages/outer-1.0.dist-info/METADATA"),
                    outer,
                ),
                (
                    format!(
                        "{root}/usr/lib/{vendored_tree}/site-packages/vendored_dep-2.0.egg-info/requires.txt"
                    ),
                    "",
                ),
            ];
            for (rel, content) in &files {
                let disk = pkg.dir_name().join(rel);
                std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
                std::fs::write(&disk, content).expect("test egg-info");
                let mut pf = pkg.files[0].clone();
                pf.name = format!("/{rel}");
                pf.path = disk.to_string_lossy().into_owned();
                pkg.files.push(pf);
            }
            let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
            check.check_binary(&pkg, &config, &mut out);
            let missing: Vec<_> = out
                .results()
                .iter()
                .filter(|(name, _)| name == "python-missing-require")
                .collect();
            if expect_finding {
                assert_eq!(missing.len(), 1, "results: {:?}", out.results());
            } else {
                assert!(missing.is_empty(), "results: {:?}", out.results());
            }
            std::fs::remove_dir_all(pkg.dir_name().join(&root)).ok();
        }
    }

    #[test]
    fn distutils_style_egg_info_file_warns_not_errors() {
        use crate::color::Color;
        use std::sync::atomic::{AtomicU64, Ordering};

        static SEQ: AtomicU64 = AtomicU64::new(0);
        let n = SEQ.fetch_add(1, Ordering::SeqCst);

        // The legacy distutils layout is a plain file named `*.egg-info`
        // (here a hand-generated `Metadata-Version: 1.0` file, the shape
        // rpm's python-rpm ships from its own CMakeLists.txt, not
        // setuptools). The finding is valid -- egg-info is deprecated --
        // but no spec-side switch produces dist-info, so it fires as a
        // Warning and must not fail the build.
        let config = Config::default();
        let mut check = PythonCheck::new(&config);
        let mut pkg = fixture_pkg_with_requires(&[]);
        pkg.requires = Vec::new();
        pkg.provides = Vec::new();
        let root = format!("egginfo-warn-{n}");
        let rel = format!("{root}/usr/lib/python3.13/site-packages/rpm-4.20.1.egg-info");
        let disk = pkg.dir_name().join(&rel);
        std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
        std::fs::write(&disk, "Metadata-Version: 1.0\nName: rpm\nVersion: 4.20.1\n")
            .expect("test egg-info");
        let mut pf = pkg.files[0].clone();
        pf.name = format!("/{rel}");
        pf.path = disk.to_string_lossy().into_owned();
        pkg.files.push(pf);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_binary(&pkg, &config, &mut out);
        let levels = out.result_levels().to_vec();
        let findings: Vec<_> = out
            .results()
            .iter()
            .zip(levels)
            .filter(|((name, _), _)| name == "python-egg-info-distutils-style")
            .map(|((name, line), level)| (name.clone(), level, line.clone()))
            .collect();
        assert_eq!(findings.len(), 1, "results: {:?}", out.results());
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-egg-info-distutils-style");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            &format!("python-test.noarch: W: python-egg-info-distutils-style /{rel}")
        );
        std::fs::remove_dir_all(pkg.dir_name().join(&root)).ok();
    }

    #[test]
    fn own_dist_provides_in_rich_expression_satisfy_requirements() {
        // A rich Provides entry's leaves split the capability into
        // name and qualifier (`python3.13dist` / `ua-parser-builtins`);
        // the satisfaction test must reconstruct the `name(qualifier)`
        // spelling, as the floor path does, or the split leaf reads
        // as a bare `python3.13dist` and satisfies nothing.
        let reqs = PythonCheck::parse_requirements("ua-parser-builtins\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = Vec::new();
            pkg.requires = Vec::new();
            pkg.provides = vec![dep(
                "(python3.13dist(ua-parser-builtins) or python3.13dist(ua-parser))",
                0,
                None,
            )];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn bare_python_require_moves_to_unflavoured_tag() {
        // #1024 §3.1: satisfaction via a bare `python-<name>` Require
        // (the in-toto shape) is reported on the new tag, with the
        // bare require string as the detail.
        let reqs = PythonCheck::parse_requirements("securesystemslib\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python-securesystemslib".to_string()];
            pkg.requires = vec![dep("python-securesystemslib", 0, None)];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-unflavoured-require");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python-test.noarch: W: python-unflavoured-require python-securesystemslib"
        );
    }

    #[test]
    fn flavoured_and_dist_spelled_requires_stay_quiet() {
        // #1024 §3.1: only the bare shape moves; the flavoured and
        // dist spellings keep satisfying silently.
        let reqs = PythonCheck::parse_requirements("securesystemslib\n", false, "3.13");
        for req_name in [
            "python313-securesystemslib",
            "python3-securesystemslib",
            "python3.13dist(securesystemslib)",
        ] {
            let findings = check_requirements_findings(&reqs, &[req_name]);
            let non_leftover: Vec<_> = findings
                .iter()
                .filter(|(n, _, _)| n != "python-leftover-require")
                .collect();
            assert!(non_leftover.is_empty(), "{req_name}: {findings:?}");
        }
    }

    #[test]
    fn rich_dep_bare_branch_demotes_despite_full_sibling() {
        // Branches are judged independently, as in the floor
        // comparison: the bare alternative resolves through the
        // unflavoured name and guarantees no flavour, so the match
        // is bare-only even beside a fully-shaped sibling branch.
        let reqs = PythonCheck::parse_requirements("securesystemslib\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names =
                vec!["(python-securesystemslib or python3.13dist(securesystemslib))".to_string()];
            pkg.requires = vec![dep(
                "(python-securesystemslib or python3.13dist(securesystemslib))",
                0,
                None,
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, _, line) = &findings[0];
        assert_eq!(name, "python-unflavoured-require");
        assert!(line.contains("python-securesystemslib"), "line: {line}");
    }

    #[test]
    fn floor_sees_stem_variants() {
        use crate::color::Color;

        // A stem-satisfied requirement no longer silences the floor
        // matcher: the stem variant matches the RPM require, so the
        // unversioned RPM floor fires against the metadata floor.
        let mut config = Config::default();
        let mut row = toml::Table::new();
        row.insert(
            "module".to_string(),
            toml::Value::String("pygobject".to_string()),
        );
        row.insert(
            "stems".to_string(),
            toml::Value::Array(vec![toml::Value::String("gobject".to_string())]),
        );
        config.configuration.insert(
            "PythonModuleStems".to_string(),
            toml::Value::Array(vec![toml::Value::Table(row)]),
        );
        let reqs = PythonCheck::parse_requirements("pygobject>=2.0\n", false, "3.13");
        let mut pkg = fixture_pkg_with_requires(&[]);
        pkg.requires = vec![dep("python3-gobject", 0, None)];
        let check = PythonCheck::new(&config);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_require_floor(&pkg, &mut out, &reqs[0]);
        assert_eq!(out.results().len(), 1, "results: {:?}", out.results());
        assert_eq!(
            out.results()[0].0,
            "python-require-unversioned-despite-metadata-floor"
        );
        assert_eq!(out.result_levels()[0], Level::Warning);
        assert_eq!(
            out.results()[0].1,
            "python-test.noarch: W: python-require-unversioned-despite-metadata-floor pygobject metadata-floor 2.0 rpm-floor unversioned"
        );
        // Without stems the same shape stays silent: no variant matches.
        let plain_config = Config::default();
        let plain = PythonCheck::new(&plain_config);
        let mut out = Filter::new(&plain_config, Color::for_tty(false)).unwrap();
        plain.check_require_floor(&pkg, &mut out, &reqs[0]);
        assert!(out.results().is_empty(), "results: {:?}", out.results());
    }

    #[test]
    fn ceiling_sees_stem_variants() {
        use crate::color::Color;

        // Same shape as the floor case on the ceiling side: the stem
        // variant matches the RPM require, so a ceiling below the
        // metadata ceiling fires instead of staying silent.
        let mut config = Config::default();
        let mut row = toml::Table::new();
        row.insert(
            "module".to_string(),
            toml::Value::String("pygobject".to_string()),
        );
        row.insert(
            "stems".to_string(),
            toml::Value::Array(vec![toml::Value::String("gobject".to_string())]),
        );
        config.configuration.insert(
            "PythonModuleStems".to_string(),
            toml::Value::Array(vec![toml::Value::Table(row)]),
        );
        let reqs = PythonCheck::parse_requirements("pygobject>=2.0,<3.0\n", false, "3.13");
        let mut pkg = fixture_pkg_with_requires(&[]);
        pkg.requires = vec![dep(
            "python3-gobject",
            crate::pkg::dep::RPMSENSE_LESS,
            Some("2.5"),
        )];
        let check = PythonCheck::new(&config);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_require_ceiling(&pkg, &mut out, &reqs[0]);
        assert_eq!(out.results().len(), 1, "results: {:?}", out.results());
        assert_eq!(
            out.results()[0].0,
            "python-require-upper-bound-contradicts-metadata"
        );
        assert_eq!(out.result_levels()[0], Level::Info);
        assert_eq!(
            out.results()[0].1,
            "python-test.noarch: I: python-require-upper-bound-contradicts-metadata pygobject metadata-ceiling < 3.0 rpm-upper-bound < 2.5"
        );
        // Without stems the same shape stays silent: no variant matches.
        let plain_config = Config::default();
        let plain = PythonCheck::new(&plain_config);
        let mut out = Filter::new(&plain_config, Color::for_tty(false)).unwrap();
        plain.check_require_ceiling(&pkg, &mut out, &reqs[0]);
        assert!(out.results().is_empty(), "results: {:?}", out.results());
    }

    #[test]
    fn floor_below_metadata_fires() {
        // #1024 §3.3: the metadata declares `>=0.22`, the RPM floor
        // sits at 0.21.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) >= 0.21".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                Some("0.21"),
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-require-floor-below-metadata");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python-test.noarch: W: python-require-floor-below-metadata dulwich metadata-floor 0.22 rpm-floor 0.21"
        );
    }

    #[test]
    fn floor_rich_dist_require_below_metadata_fires() {
        // Rich leaves split the capability name from its qualifier,
        // so the floor check must reconstruct
        // `python3.13dist(dulwich)` before classifying; the bare
        // name alone never matches and the canonical floored rich
        // shape stayed quiet below the metadata floor.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec![
                "(python3.13dist(dulwich) >= 0.21 or python3.13dist(dulwich) >= 0.21)".to_string(),
            ];
            pkg.requires = vec![dep(
                "(python3.13dist(dulwich) >= 0.21 or python3.13dist(dulwich) >= 0.21)",
                0,
                None,
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-require-floor-below-metadata");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python-test.noarch: W: python-require-floor-below-metadata dulwich metadata-floor 0.22 rpm-floor 0.21"
        );
    }

    #[test]
    fn floor_rich_unversioned_branch_fires_unversioned() {
        // #1177 item 9: branches are judged separately - the
        // floored branch clearing the metadata floor does not hide
        // the unversioned alternative beside it.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names =
                vec!["(python3.13dist(dulwich) >= 0.30 or python3-dulwich)".to_string()];
            pkg.requires = vec![dep(
                "(python3.13dist(dulwich) >= 0.30 or python3-dulwich)",
                0,
                None,
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-require-unversioned-despite-metadata-floor");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python-test.noarch: W: python-require-unversioned-despite-metadata-floor dulwich metadata-floor 0.22 rpm-floor unversioned"
        );
    }

    #[test]
    fn ceiling_below_metadata_ceiling_fires() {
        // #1232: the metadata declares `>=0.20,<0.24`; the RPM
        // Require caps at 0.23, cutting the declared range.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20,<0.24\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) < 0.23".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS,
                Some("0.23"),
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-require-upper-bound-contradicts-metadata");
        assert_eq!(*level, Level::Info);
        assert_eq!(
            line,
            "python-test.noarch: I: python-require-upper-bound-contradicts-metadata dulwich metadata-ceiling < 0.24 rpm-upper-bound < 0.23"
        );
    }

    #[test]
    fn ceiling_without_metadata_ceiling_fires() {
        // #1232: the metadata declares no upper end; any RPM upper
        // bound narrows the declared range.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) < 2".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS,
                Some("2"),
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-require-upper-bound-contradicts-metadata");
        assert_eq!(*level, Level::Info);
        assert_eq!(
            line,
            "python-test.noarch: I: python-require-upper-bound-contradicts-metadata dulwich metadata-ceiling none rpm-upper-bound < 2"
        );
    }

    #[test]
    fn ceiling_negating_metadata_floor_fires() {
        // #1232: the RPM cap sits at the metadata floor itself, so
        // no version satisfies both sides.
        let reqs = PythonCheck::parse_requirements("dulwich>=2\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) < 2".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS,
                Some("2"),
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, _, line) = &findings[0];
        assert_eq!(name, "python-require-upper-bound-contradicts-metadata");
        assert!(line.contains("rpm-upper-bound < 2"), "line: {line}");
    }

    #[test]
    fn ceiling_consistent_with_metadata_stays_quiet() {
        // #1232 near misses: an RPM upper bound equal to the
        // declared ceiling, looser than it, or inclusive at the
        // declared (exclusive) ceiling cuts nothing the metadata
        // admits.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20,<0.24\n", false, "3.13");
        for (flags, ver) in [
            (crate::pkg::dep::RPMSENSE_LESS, "0.24"),
            (crate::pkg::dep::RPMSENSE_LESS, "0.25"),
            (
                crate::pkg::dep::RPMSENSE_LESS | crate::pkg::dep::RPMSENSE_EQUAL,
                "0.24",
            ),
        ] {
            let findings = findings_with_pkg(&reqs, |pkg| {
                pkg.req_names = vec![format!("python3.13dist(dulwich) {ver}")];
                pkg.requires = vec![dep("python3.13dist(dulwich)", flags, Some(ver))];
            });
            assert!(
                !tags_of(&findings).contains(&"python-require-upper-bound-contradicts-metadata"),
                "{ver}: {findings:?}"
            );
        }
    }

    #[test]
    fn ceiling_exclusive_at_metadata_pin_fires_inclusive_quiet() {
        // #1232: the metadata pins `==1.2`; an exclusive RPM cap at
        // 1.2 excludes the pinned version itself, an inclusive one
        // admits exactly it.
        let reqs = PythonCheck::parse_requirements("dulwich==1.2\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) < 1.2".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS,
                Some("1.2"),
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, _, line) = &findings[0];
        assert_eq!(name, "python-require-upper-bound-contradicts-metadata");
        assert!(line.contains("metadata-ceiling == 1.2"), "line: {line}");

        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) <= 1.2".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS | crate::pkg::dep::RPMSENSE_EQUAL,
                Some("1.2"),
            )];
        });
        assert!(
            !tags_of(&findings).contains(&"python-require-upper-bound-contradicts-metadata"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn ceiling_wildcard_metadata_range_fires_and_matches() {
        // #1232: `==1.2.*` declares the range [1.2, 1.3); a cap
        // below 1.2 cuts it, a cap at the implied end matches it.
        let reqs = PythonCheck::parse_requirements("dulwich==1.2.*\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) < 1.2".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS,
                Some("1.2"),
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, _, line) = &findings[0];
        assert_eq!(name, "python-require-upper-bound-contradicts-metadata");
        assert!(line.contains("metadata-ceiling == 1.2.*"), "line: {line}");

        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) < 1.3".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS,
                Some("1.3"),
            )];
        });
        assert!(
            !tags_of(&findings).contains(&"python-require-upper-bound-contradicts-metadata"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn ceiling_tilde_metadata_range_fires_and_matches() {
        // #1232: `~=1.4.5` declares [1.4.5, 1.5); a cap inside it
        // cuts it, a cap at 1.5 matches it.
        let reqs = PythonCheck::parse_requirements("dulwich~=1.4.5\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) < 1.4.9".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS,
                Some("1.4.9"),
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(
            findings[0].0,
            "python-require-upper-bound-contradicts-metadata"
        );

        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) < 1.5".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS,
                Some("1.5"),
            )];
        });
        assert!(
            !tags_of(&findings).contains(&"python-require-upper-bound-contradicts-metadata"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn ceiling_lower_bound_only_and_other_distribution_stay_quiet() {
        // #1232 near misses: a floor-only Require carries no upper
        // bound to contradict with, and an upper bound on a
        // distribution the metadata does not declare is not this
        // finding's business.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec![
                "python3.13dist(dulwich) >= 0.21".to_string(),
                "python3.13dist(otherlib) < 2".to_string(),
            ];
            pkg.requires = vec![
                dep(
                    "python3.13dist(dulwich)",
                    crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                    Some("0.21"),
                ),
                dep(
                    "python3.13dist(otherlib)",
                    crate::pkg::dep::RPMSENSE_LESS,
                    Some("2"),
                ),
            ];
        });
        assert!(
            !tags_of(&findings).contains(&"python-require-upper-bound-contradicts-metadata"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn ceiling_rich_branches_join_by_max() {
        // #1232: alternatives widen the permitted range - the
        // entry's ceiling is its loosest branch. Both branches
        // below the declared ceiling: the entry fires, naming the
        // loosest (0.23). One branch at the declared ceiling: the
        // entry admits everything the metadata does - quiet.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20,<0.24\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec![
                "(python3.13dist(dulwich) < 0.22 or python3.13dist(dulwich) < 0.23)".to_string(),
            ];
            pkg.requires = vec![dep(
                "(python3.13dist(dulwich) < 0.22 or python3.13dist(dulwich) < 0.23)",
                0,
                None,
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, _, line) = &findings[0];
        assert_eq!(name, "python-require-upper-bound-contradicts-metadata");
        assert!(line.contains("rpm-upper-bound < 0.23"), "line: {line}");

        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec![
                "(python3.13dist(dulwich) < 0.22 or python3.13dist(dulwich) < 0.24)".to_string(),
            ];
            pkg.requires = vec![dep(
                "(python3.13dist(dulwich) < 0.22 or python3.13dist(dulwich) < 0.24)",
                0,
                None,
            )];
        });
        assert!(
            !tags_of(&findings).contains(&"python-require-upper-bound-contradicts-metadata"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn ceiling_unversioned_branch_opens_entry() {
        // #1232: an unversioned alternative beside the capped one
        // admits any version, so the entry as a whole cuts nothing.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20,<0.24\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names =
                vec!["(python3.13dist(dulwich) < 0.23 or python3.13dist(dulwich))".to_string()];
            pkg.requires = vec![dep(
                "(python3.13dist(dulwich) < 0.23 or python3.13dist(dulwich))",
                0,
                None,
            )];
        });
        assert!(
            !tags_of(&findings).contains(&"python-require-upper-bound-contradicts-metadata"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn ceiling_no_usable_ceiling_branch_opens_entry() {
        // #1243 item 1: a branch carrying no usable ceiling admits
        // versions above its sibling branch's ceiling, so the entry
        // as a whole caps nothing -- whether the branch is
        // floor-only or carries only an unparsable ceiling clause.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20,<0.24\n", false, "3.13");
        for rich in [
            "(python3.13dist(dulwich) < 0.23 or python3.13dist(dulwich) >= 0.20)",
            "(python3.13dist(dulwich) < 0.23 or python3.13dist(dulwich) < not-a-version)",
        ] {
            let findings = findings_with_pkg(&reqs, |pkg| {
                pkg.req_names = vec![rich.to_string()];
                pkg.requires = vec![dep(rich, 0, None)];
            });
            assert!(
                !tags_of(&findings).contains(&"python-require-upper-bound-contradicts-metadata"),
                "rich {rich} must stay quiet: {findings:?}"
            );
        }
    }

    #[test]
    fn ceiling_garbled_metadata_ceiling_stays_quiet() {
        // #1243 item 2: a metadata range whose only upper clause is
        // garbled declares no usable ceiling, but it is not an
        // unbounded range -- an RPM ceiling does not fire for it.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20,<garbled\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) < 0.23".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_LESS,
                Some("0.23"),
            )];
        });
        assert!(
            !tags_of(&findings).contains(&"python-require-upper-bound-contradicts-metadata"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn prefix_bump_overflow_degrades_to_no_ceiling() {
        // #1243 item 3: incrementing a u64::MAX segment must not
        // panic (debug) or wrap (release); it yields no ceiling.
        let base = Pep440Version::new(vec![u64::MAX]);
        assert_eq!(PythonCheck::prefix_bump(&base, false), None);
        assert_eq!(PythonCheck::prefix_bump(&base, true), None);
        let reqs =
            PythonCheck::parse_requirements("dulwich==18446744073709551615.*\n", false, "3.13");
        assert!(PythonCheck::metadata_ceiling(&reqs[0]).is_none());
    }

    #[test]
    fn ceiling_entries_join_by_min() {
        // #1232: separate entries are conjunctive - the tightest
        // entry ceiling is the effective one and is named.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20,<0.24\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec![
                "python3.13dist(dulwich) < 0.25".to_string(),
                "python3.13dist(dulwich) <= 0.23".to_string(),
            ];
            pkg.requires = vec![
                dep(
                    "python3.13dist(dulwich)",
                    crate::pkg::dep::RPMSENSE_LESS,
                    Some("0.25"),
                ),
                dep(
                    "python3.13dist(dulwich)",
                    crate::pkg::dep::RPMSENSE_LESS | crate::pkg::dep::RPMSENSE_EQUAL,
                    Some("0.23"),
                ),
            ];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, _, line) = &findings[0];
        assert_eq!(name, "python-require-upper-bound-contradicts-metadata");
        assert!(line.contains("rpm-upper-bound <= 0.23"), "line: {line}");
    }

    #[test]
    fn ceiling_exact_pin_caps_range() {
        // #1232: an exact pin admits one version only, so it caps
        // the declared range like any other upper bound.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.20\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich)".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_EQUAL,
                Some("0.21"),
            )];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, _, line) = &findings[0];
        assert_eq!(name, "python-require-upper-bound-contradicts-metadata");
        assert!(line.contains("rpm-upper-bound = 0.21"), "line: {line}");
    }

    #[test]
    fn metadata_ceiling_shapes() {
        // #1232: the declared range's upper end, per specifier shape.
        let ceil = |spec: &str| {
            let reqs = PythonCheck::parse_requirements(&format!("dulwich{spec}\n"), false, "3.13");
            PythonCheck::metadata_ceiling(&reqs[0])
                .map(|c| (c.version.release().to_vec(), c.inclusive, c.text))
        };
        assert_eq!(ceil(">=1,<3"), Some((vec![3], false, "< 3".to_string())));
        assert_eq!(ceil("<=3"), Some((vec![3], true, "<= 3".to_string())));
        // The most restrictive of several ceilings wins; at equal
        // versions the exclusive one does.
        assert_eq!(
            ceil("<3,<=2.5"),
            Some((vec![2, 5], true, "<= 2.5".to_string()))
        );
        assert_eq!(ceil("<=3,<3"), Some((vec![3], false, "< 3".to_string())));
        assert_eq!(
            ceil("==1.2"),
            Some((vec![1, 2], true, "== 1.2".to_string()))
        );
        assert_eq!(
            ceil("==1.2.*"),
            Some((vec![1, 3], false, "== 1.2.*".to_string()))
        );
        assert_eq!(
            ceil("~=1.4.5"),
            Some((vec![1, 5], false, "~= 1.4.5".to_string()))
        );
        assert_eq!(ceil("~=1.4"), Some((vec![2], false, "~= 1.4".to_string())));
        // No upper constraint at all: floors, exclusions and bare
        // names leave the range unbounded above.
        assert_eq!(ceil(">=1"), None);
        assert_eq!(ceil("!=2"), None);
        assert_eq!(ceil(""), None);
    }

    #[test]
    fn leaf_ceiling_shapes() {
        // #1232: one RPM leaf's ceiling state per sense shape.
        use crate::pkg::dep::{RPMSENSE_EQUAL, RPMSENSE_GREATER, RPMSENSE_LESS};
        let leaf = |flags: u32, version: Option<&str>| crate::pkg::dep::DepLeaf {
            name: "python3.13dist(dulwich)".to_string(),
            qualifier: None,
            flags,
            epoch: None,
            version: version.map(str::to_string),
            release: None,
        };
        assert!(matches!(
            PythonCheck::leaf_ceiling(&leaf(0, None)),
            LeafCeiling::Unversioned
        ));
        assert!(matches!(
            PythonCheck::leaf_ceiling(&leaf(RPMSENSE_GREATER | RPMSENSE_EQUAL, Some("1.0"))),
            LeafCeiling::Versioned
        ));
        assert!(matches!(
            PythonCheck::leaf_ceiling(&leaf(RPMSENSE_LESS, Some("not-a-version"))),
            LeafCeiling::Versioned
        ));
        match PythonCheck::leaf_ceiling(&leaf(RPMSENSE_LESS, Some("2.0"))) {
            LeafCeiling::Ceiling(c) => {
                assert!(!c.inclusive);
                assert_eq!(c.text, "< 2.0");
            }
            _ => panic!("expected a ceiling"),
        }
        match PythonCheck::leaf_ceiling(&leaf(RPMSENSE_LESS | RPMSENSE_EQUAL, Some("2.0"))) {
            LeafCeiling::Ceiling(c) => {
                assert!(c.inclusive);
                assert_eq!(c.text, "<= 2.0");
            }
            _ => panic!("expected a ceiling"),
        }
        // `!=` is neither a floor nor a ceiling.
        assert!(matches!(
            PythonCheck::leaf_ceiling(&leaf(RPMSENSE_LESS | RPMSENSE_GREATER, Some("2.0"))),
            LeafCeiling::Versioned
        ));
        match PythonCheck::leaf_ceiling(&leaf(RPMSENSE_EQUAL, Some("2.0"))) {
            LeafCeiling::Ceiling(c) => {
                assert!(c.inclusive);
                assert_eq!(c.text, "= 2.0");
            }
            _ => panic!("expected a ceiling"),
        }
    }

    #[test]
    fn leaf_floor_not_equal_is_versioned_not_a_floor() {
        // `!=` (LESS|GREATER) admits versions below the point, so
        // it must not credit a floor at it.
        use crate::pkg::dep::{RPMSENSE_GREATER, RPMSENSE_LESS};
        let leaf = crate::pkg::dep::DepLeaf {
            name: "python3.13dist(dulwich)".to_string(),
            qualifier: None,
            flags: RPMSENSE_LESS | RPMSENSE_GREATER,
            epoch: None,
            version: Some("1.0".to_string()),
            release: None,
        };
        assert!(matches!(
            PythonCheck::leaf_floor(&leaf),
            LeafFloor::Versioned
        ));
    }

    #[test]
    fn floor_rich_all_branches_above_floor_stays_quiet() {
        // #1177 item 9: a rich require whose every branch carries a
        // floor above the metadata floor is satisfied.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec![
                "(python3.13dist(dulwich) >= 0.30 or python3.13dist(dulwich) >= 0.25)".to_string(),
            ];
            pkg.requires = vec![dep(
                "(python3.13dist(dulwich) >= 0.30 or python3.13dist(dulwich) >= 0.25)",
                0,
                None,
            )];
        });
        let tags = tags_of(&findings);
        assert!(
            !tags.contains(&"python-require-unversioned-despite-metadata-floor"),
            "findings: {findings:?}"
        );
        assert!(
            !tags.contains(&"python-require-floor-below-metadata"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn floor_unversioned_entry_joins_floored_entry_by_conjunction() {
        // Separate require entries are conjunctive: the unversioned
        // entry contributes no floor, but the joined floor is the
        // floored entry's, so the below tag fires with it - the
        // unversioned tag fires only when no entry carries a floor.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec![
                "python3-dulwich".to_string(),
                "python3.13dist(dulwich) >= 0.21".to_string(),
            ];
            pkg.requires = vec![
                dep("python3-dulwich", 0, None),
                dep(
                    "python3.13dist(dulwich)",
                    crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                    Some("0.21"),
                ),
            ];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, _, line) = &findings[0];
        assert_eq!(name, "python-require-floor-below-metadata");
        assert_eq!(
            line,
            "python-test.noarch: W: python-require-floor-below-metadata dulwich metadata-floor 0.22 rpm-floor 0.21"
        );
    }

    #[test]
    fn floor_unversioned_entry_beside_clearing_entry_is_quiet() {
        // The conjunction again: a sibling entry whose floor meets
        // the metadata's satisfies the requirement, so the
        // unversioned entry fires neither floor tag.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec![
                "python3-dulwich".to_string(),
                "python3.13dist(dulwich) >= 0.22".to_string(),
            ];
            pkg.requires = vec![
                dep("python3-dulwich", 0, None),
                dep(
                    "python3.13dist(dulwich)",
                    crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                    Some("0.22"),
                ),
            ];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn split_rich_atoms_deeply_nested_beyond_depth_budget_returns() {
        // A crafted deeply nested require must not recurse without
        // bound and abort the run: past the shared rich-depth
        // budget the remaining group is kept as a leaf atom.
        let nested = format!(
            "{}python3.13dist(dulwich){}",
            "(".repeat(200),
            ")".repeat(200)
        );
        let atoms = PythonCheck::split_rich_atoms(&nested);
        assert!(!atoms.is_empty(), "atoms: {atoms:?}");
    }

    #[test]
    fn floor_unversioned_require_fires() {
        // #1024 §3.3: a matching RPM Require with no version at all
        // carries no floor.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3-dulwich".to_string()];
            pkg.requires = vec![dep("python3-dulwich", 0, None)];
        });
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-require-unversioned-despite-metadata-floor");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python-test.noarch: W: python-require-unversioned-despite-metadata-floor dulwich metadata-floor 0.22 rpm-floor unversioned"
        );
    }

    #[test]
    fn rpm_to_pep440_caret_multibyte_straddle_does_not_panic() {
        // #1177 item 1: the `post` probe after `^` sliced the
        // remaining string at byte 4; a multibyte character
        // straddling that offset panicked the conversion.
        let _ = rpm_to_pep440("1.0^a\u{e9}\u{e9}", None);
        // The generator spelling is still consumed as a post segment.
        assert!(rpm_to_pep440("2.9^post0", None).is_some());
    }

    #[test]
    fn floor_unparsable_versioned_require_stays_quiet() {
        // #1177 item 2: a matching Require carrying a version whose
        // value does not parse is versioned, not unversioned:
        // neither floor tag fires for it alone.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(dulwich) >= notaversion".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(dulwich)",
                crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                Some("notaversion"),
            )];
        });
        let tags = tags_of(&findings);
        assert!(
            !tags.contains(&"python-require-unversioned-despite-metadata-floor"),
            "findings: {findings:?}"
        );
        assert!(
            !tags.contains(&"python-require-floor-below-metadata"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn floor_unversioned_leaf_fires_alongside_unparsable_one() {
        // #1177 item 2: an unparsable versioned leaf does not mask
        // a truly unversioned matching leaf.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec![
                "python3-dulwich".to_string(),
                "python3.13dist(dulwich) >= notaversion".to_string(),
            ];
            pkg.requires = vec![
                dep("python3-dulwich", 0, None),
                dep(
                    "python3.13dist(dulwich)",
                    crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                    Some("notaversion"),
                ),
            ];
        });
        let unversioned: Vec<_> = findings
            .iter()
            .filter(|(n, _, _)| n == "python-require-unversioned-despite-metadata-floor")
            .collect();
        assert_eq!(unversioned.len(), 1, "findings: {findings:?}");
    }

    #[test]
    fn split_head_spaced_extras_are_parsed() {
        // #1177 item 3: a space before the extras bracket must not
        // silently drop the extras.
        let (name, extras, specifier) = PythonCheck::split_head("Twisted [tls]>=14.0");
        assert_eq!(name, "Twisted");
        assert_eq!(extras, vec!["tls".to_string()]);
        assert_eq!(specifier, ">=14.0");
    }

    #[test]
    fn split_rich_atoms_stray_paren_keeps_operators_live() {
        // #1177 item 4: a stray `)` clamps the depth at zero
        // instead of pushing it negative, which deadened every
        // following depth-0 operator.
        let atoms = PythonCheck::split_rich_atoms("python3-a) or python3-b");
        assert_eq!(
            atoms,
            vec!["python3-a)".to_string(), "python3-b".to_string()]
        );
    }

    #[test]
    fn split_rich_atoms_without_is_an_operator() {
        // #1177 item 4: `without` separates atoms at depth 0,
        // like `with` does.
        let atoms = PythonCheck::split_rich_atoms("(python3-a without python3-b)");
        assert_eq!(
            atoms,
            vec!["python3-a".to_string(), "python3-b".to_string()]
        );
    }

    #[test]
    fn split_rich_atoms_whitespace_variants_split() {
        // #1177 item 4: tabs and runs of spaces separate words
        // exactly like single spaces.
        let atoms = PythonCheck::split_rich_atoms("python3-a\tor  python3-b");
        assert_eq!(
            atoms,
            vec!["python3-a".to_string(), "python3-b".to_string()]
        );
    }

    #[test]
    fn dist_info_version_mismatch_fires_for_python3_dash_sources() {
        // #1177 item 6: `python3-foo` and `python313-foo` source
        // names are python sources too, not only `python-foo`.
        for source in ["python3-foo-2.0-1.src.rpm", "python313-foo-2.0-1.src.rpm"] {
            let findings = dist_info_findings("python3-foo", Some(source), "foo", "2.0");
            assert_eq!(findings.len(), 1, "{source}: {findings:?}");
            assert_eq!(findings[0].0, "python-dist-info-version-mismatch");
        }
        // A non-python source stays quiet on the general arm.
        let findings =
            dist_info_findings("python3-foo", Some("kde-foo-2.0-1.src.rpm"), "foo", "2.0");
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn classify_atom_flavour_prefix_is_case_insensitive() {
        // #1177 item 7: the `python` flavour prefix matches
        // case-insensitively, like the variant comparison itself.
        let variants = vec!["dulwich".to_string()];
        assert!(matches!(
            PythonCheck::classify_atom("Python3-dulwich", &variants),
            Some(AtomMatch::Full)
        ));
        assert!(matches!(
            PythonCheck::classify_atom("PYTHON313-dulwich", &variants),
            Some(AtomMatch::Full)
        ));
        assert!(matches!(
            PythonCheck::classify_atom("Python-dulwich", &variants),
            Some(AtomMatch::Bare)
        ));
    }

    #[test]
    fn classify_atom_dotted_flavour_is_full() {
        // #1177 item 5: the dotted flavour spelling
        // (`python3.13-dulwich`) classifies Full, as the check's
        // description promises; a dotted non-flavour and a dotted
        // flavour on a different module stay unmatched.
        let variants = vec!["dulwich".to_string()];
        assert!(matches!(
            PythonCheck::classify_atom("python3.13-dulwich", &variants),
            Some(AtomMatch::Full)
        ));
        assert!(PythonCheck::classify_atom("python3.x-dulwich", &variants).is_none());
        assert!(PythonCheck::classify_atom("python3.13-other", &variants).is_none());
        // A flavour of only dots carries no digit and is no flavour.
        assert!(PythonCheck::classify_atom("python.-dulwich", &variants).is_none());
        assert!(PythonCheck::classify_atom("python..-dulwich", &variants).is_none());
    }

    #[test]
    fn metadata_requires_dist_uses_the_header_block() {
        // Requires-Dist extraction shares the header helper: the
        // field name matches case-insensitively, a folded
        // continuation line is not a header, and the block ends at
        // the first blank line.
        let content = "Metadata-Version: 2.1\nName: demo\nDescription: folded\n Requires-Dist: foldedfake\nrequires-dist: lowerreq\nRequires-Dist: realreq>=1.0\n\nRequires-Dist: bodyreq\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.13");
        let names: Vec<&str> = reqs.iter().map(|r| r.name.as_str()).collect();
        assert_eq!(names, ["lowerreq", "realreq"]);
    }

    #[test]
    fn metadata_folded_requires_dist_keeps_continuation() {
        // A folded specifier keeps its second half: the floor and
        // the ceiling both come from the joined range, not from a
        // truncation at the fold.
        let content = "Metadata-Version: 2.1\nName: demo\nRequires-Dist: foo (>=1.0,\n <2.0)\n\n";
        let reqs = PythonCheck::parse_requirements(content, true, "3.13");
        assert_eq!(reqs.len(), 1);
        let (floor, _) = PythonCheck::metadata_floor(&reqs[0]).expect("floor");
        assert_eq!(floor.release().to_vec(), vec![1, 0]);
        let ceiling = PythonCheck::metadata_ceiling(&reqs[0]).expect("ceiling");
        assert_eq!(ceiling.version.release().to_vec(), vec![2, 0]);
        assert!(!ceiling.inclusive);
    }

    #[test]
    fn metadata_header_is_case_insensitive_and_stops_at_blank_line() {
        // #1177 item 8: header names match case-insensitively, and
        // the header block ends at the first blank line.
        let content = "Metadata-Version: 2.1\nname: foo\nVersion: 1.2\n\nVersion: 9.9\n";
        assert_eq!(
            PythonCheck::metadata_header(content, "Name"),
            Some("foo".to_string())
        );
        assert_eq!(
            PythonCheck::metadata_header(content, "Version"),
            Some("1.2".to_string())
        );
        let body_only = "Metadata-Version: 2.1\n\nName: bar\n";
        assert_eq!(PythonCheck::metadata_header(body_only, "Name"), None);
    }

    #[test]
    fn dotted_flavour_require_satisfies_end_to_end() {
        // The dotted flavour spelling classifies Full, and the
        // satisfaction pattern accepts the same grammar, so a
        // `python3.13-<name>` Require at the metadata floor leaves
        // no missing, unflavoured or floor finding.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13-dulwich >= 0.22".to_string()];
            pkg.requires = vec![dep(
                "python3.13-dulwich",
                crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                Some("0.22"),
            )];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn require_satisfied_matches_non_leading_rich_atom() {
        // #1177 item 10: satisfaction can come from any atom of a
        // rich require, not only the leading one.
        let req_names = vec!["(python3-other or python3-requests)".to_string()];
        assert!(PythonCheck::require_satisfied(
            &req_names,
            &requirement("requests"),
            &[]
        ));
        assert!(!PythonCheck::require_satisfied(
            &req_names,
            &requirement("urllib3"),
            &[]
        ));
    }

    #[test]
    fn floor_met_or_exceeded_stays_quiet() {
        // #1024 §3.3: RPM floors at or above the metadata floor.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        for rpm_ver in ["0.22", "0.23", "1.0"] {
            let findings = findings_with_pkg(&reqs, |pkg| {
                pkg.req_names = vec![format!("python3.13dist(dulwich) >= {rpm_ver}")];
                pkg.requires = vec![dep(
                    "python3.13dist(dulwich)",
                    crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                    Some(rpm_ver),
                )];
            });
            assert!(findings.is_empty(), "rpm {rpm_ver}: {findings:?}");
        }
    }

    #[test]
    fn floor_generator_caret_spelling_counts_as_post() {
        // #1024 §3.3 quiet rule: the generator spelling
        // `>= 2.9^post0` is a floor of 2.9.post0 and meets a
        // metadata floor of 2.9. (The require string itself keeps
        // whatever `python-missing-require` verdict the reference
        // gives it — the `^` is outside that check's version
        // grammar; only the floor tag is asserted here.)
        let reqs = PythonCheck::parse_requirements("something>=2.9\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(something) >= 2.9^post0".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(something)",
                crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                Some("2.9^post0"),
            )];
        });
        assert!(
            !tags_of(&findings).contains(&"python-require-floor-below-metadata"),
            "findings: {findings:?}"
        );
        // The reconstructed floor is a floor: the unversioned tag,
        // which fires only when no usable floor exists, stays quiet
        // as well -- neither floor tag may fire on the caret shape.
        assert!(
            !tags_of(&findings).contains(&"python-require-unversioned-despite-metadata-floor"),
            "findings: {findings:?}"
        );
    }

    #[test]
    fn floor_not_equal_only_requirement_declares_no_floor() {
        // #1024 §3.3 quiet rule: `!=`-only requirements have no
        // lower bound to compare.
        let reqs = PythonCheck::parse_requirements("dulwich!=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3-dulwich".to_string()];
            pkg.requires = vec![dep("python3-dulwich", 0, None)];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn floor_without_rpm_match_is_missing_require_only() {
        // #1024 §3.3: no RPM Require names the requirement at all —
        // that is `python-missing-require`'s finding alone.
        let reqs = PythonCheck::parse_requirements("dulwich>=0.22\n", false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = Vec::new();
            pkg.requires = Vec::new();
        });
        assert_eq!(tags_of(&findings), ["python-missing-require"]);
    }

    #[test]
    fn floor_marker_false_branch_stays_quiet() {
        // #1024 §3.3 quiet rule (the python313-mistral-common
        // shape): the strict floor sits under a marker that is false
        // for this dist-info's python; the true branch's floor is
        // what the RPM Requires carry.
        let content = "mistral-lib>=2.12; python_version >= \"3.14\"\n\
                       mistral-lib>=2.7; python_version < \"3.14\"\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.13");
        let findings = findings_with_pkg(&reqs, |pkg| {
            pkg.req_names = vec!["python3.13dist(mistral-lib) >= 2.7".to_string()];
            pkg.requires = vec![dep(
                "python3.13dist(mistral-lib)",
                crate::pkg::dep::RPMSENSE_GREATER | crate::pkg::dep::RPMSENSE_EQUAL,
                Some("2.7"),
            )];
        });
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    /// Run `check_dist_info_version` over a fixture package; the
    /// fixture's RPM version is `1`.
    fn dist_info_findings(
        pkg_name: &str,
        source_rpm: Option<&str>,
        dist_name: &str,
        metadata_version: &str,
    ) -> Vec<(String, Level, String)> {
        use crate::color::Color;
        let rpm = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let mut pkg = Pkg::open(&rpm, &std::env::temp_dir(), true).expect("open fixture pkg");
        pkg.name = pkg_name.to_string();
        pkg.arch = "noarch".to_string();
        pkg.source_rpm = source_rpm.map(str::to_string);
        let config = Config::default();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let check = PythonCheck::new(&config);
        let di = DistInfo {
            reqs: Vec::new(),
            python_version: "3.13".to_string(),
            dir: String::new(),
            dist_name: Some(dist_name.to_string()),
            metadata_version: Some(metadata_version.to_string()),
        };
        check.check_dist_info_version(&pkg, &mut out, &di);
        let levels = out.result_levels().to_vec();
        out.results()
            .iter()
            .zip(levels)
            .map(|((name, line), level)| (name.clone(), level, line.clone()))
            .collect()
    }

    #[test]
    fn dist_info_version_mismatch_fires_for_python_source() {
        // #1024 §3.2 general arm: own-name dist-info at 2.0 in an
        // RPM at version 1 (the fixture's), python-* source.
        let findings =
            dist_info_findings("python3-foo", Some("python-foo-1-1.src.rpm"), "foo", "2.0");
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-dist-info-version-mismatch");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python3-foo.noarch: W: python-dist-info-version-mismatch foo 2.0 1"
        );
    }

    #[test]
    fn dist_info_pep440_equal_spelling_stays_quiet() {
        // #1024 §3.2 quiet rule: `1.0` and the RPM's `1` are the
        // same PEP 440 version (zero-padded release).
        let findings =
            dist_info_findings("python3-foo", Some("python-foo-1-1.src.rpm"), "foo", "1.0");
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn dist_info_v_prefix_parses_at_check_level() {
        // The swap accepts `v`-prefixed versions at the parse level;
        // the check level follows: `v1.0` against RPM `1` is quiet,
        // `v2.0` against RPM `1` fires.
        let quiet =
            dist_info_findings("python3-foo", Some("python-foo-1-1.src.rpm"), "foo", "v1.0");
        assert!(quiet.is_empty(), "findings: {quiet:?}");
        let findings =
            dist_info_findings("python3-foo", Some("python-foo-1-1.src.rpm"), "foo", "v2.0");
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(findings[0].0, "python-dist-info-version-mismatch");
        assert_eq!(
            findings[0].2,
            "python3-foo.noarch: W: python-dist-info-version-mismatch foo v2.0 1"
        );
    }

    #[test]
    fn dist_info_mismatch_in_non_python_source_stays_quiet() {
        // #1024 §3.2 scope: the general arm covers `python-*`
        // sources only.
        let findings = dist_info_findings("bar", Some("bar-1-1.src.rpm"), "bar", "2.0");
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn dist_info_version_zero_arm_fires_for_any_source() {
        // #1024 §3.2 version-0 arm: an own-name dist-info stamped
        // 0.0.0 inside a non-0 RPM, whatever the source.
        let findings = dist_info_findings("bar", Some("bar-1-1.src.rpm"), "bar", "0.0.0");
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(findings[0].0, "python-dist-info-version-mismatch");
        assert_eq!(
            findings[0].2,
            "bar.noarch: W: python-dist-info-version-mismatch bar 0.0.0 1"
        );
    }

    #[test]
    fn dist_info_not_own_name_stays_quiet() {
        // #1024 §3.2 quiet rule: cockpit-bridge ships a `cockpit`
        // dist-info at 0 — not its own name, never a finding.
        let findings = dist_info_findings(
            "cockpit-bridge",
            Some("cockpit-1-1.src.rpm"),
            "cockpit",
            "0.0.0",
        );
        assert!(findings.is_empty(), "findings: {findings:?}");
    }

    #[test]
    fn pep440_equal_spellings_compare_equal() {
        // #1024 §3.2: the PEP 440 census quiet rules — trailing
        // zero segments and local segments do not differ.
        for (a, b) in [
            ("2.18", "2.18.0"),
            ("1.0", "1"),
            ("1.0+git", "1.0"),
            ("0.33.3+git20150318", "0.33.3"),
            ("1.0a", "1.0a0"),
            ("1.0-1", "1.0.post1"),
            ("1.0_alpha1", "1.0a1"),
        ] {
            let (va, vb) = (pep440_parse(a).unwrap(), pep440_parse(b).unwrap());
            assert_eq!(va.cmp(&vb), std::cmp::Ordering::Equal, "{a} vs {b}");
        }
    }

    #[test]
    fn pep440_ordering_follows_the_spec() {
        let chain = [
            "1.0.dev1",
            "1.0a1.dev1",
            "1.0a1",
            "1.0a2",
            "1.0b1",
            "1.0rc1",
            "1.0",
            "1.0.post1.dev1",
            "1.0.post1",
            "1.0.1",
        ];
        for w in chain.windows(2) {
            let (va, vb) = (pep440_parse(w[0]).unwrap(), pep440_parse(w[1]).unwrap());
            assert_eq!(va.cmp(&vb), std::cmp::Ordering::Less, "{} < {}", w[0], w[1]);
        }
        let epoch = pep440_parse("1!0.1").unwrap();
        let plain = pep440_parse("2.0").unwrap();
        assert_eq!(epoch.cmp(&plain), std::cmp::Ordering::Greater);
    }

    #[test]
    fn pep440_rejects_non_versions() {
        assert!(pep440_parse("").is_none());
        assert!(pep440_parse("abc").is_none());
        assert!(pep440_parse("1.0a1.2").is_none());
        assert!(pep440_parse("1.0.x").is_none());
    }

    #[test]
    fn pep440_v_prefix_accepted_and_malformed_rejected() {
        // The swap fixes a real gap — the hand-rolled parser rejected
        // `v`-prefixed versions — and tightens the malformed
        // spellings it leniently accepted; every caller already
        // treats `None` as "no usable version" and stays quiet.
        assert!(pep440_parse("v1.0").is_some());
        // Empty segments and trailing separators.
        for bad in ["1.0..1", "1.0-", "1.0-1-2", "1.0_", "1.0.", ".1.0", "1..0"] {
            assert!(pep440_parse(bad).is_none(), "{bad}");
        }
        // `X.Y-N.rest`: the old parser read these as longer release
        // segments (`1.0-1.2` was release [1, 0, 1, 2]); PEP 440
        // reads `-N` as a post-release and rejects the rest.
        for bad in ["1.0-1.2", "1.0-1a1", "1.0-1a", "1.0-2-3", "1.0-0.1"] {
            assert!(pep440_parse(bad).is_none(), "{bad}");
        }
        // `1.0a1-1` newly parses as `1.0a1.post1` (the old parser
        // rejected it), and `1.0_1-2` is reinterpreted as
        // `1.0.1.post2` (it was release [1, 0, 1, 2]) — the one
        // value-changing case.
        assert_eq!(
            pep440_parse("1.0a1-1")
                .unwrap()
                .cmp(&pep440_parse("1.0a1.post1").unwrap()),
            std::cmp::Ordering::Equal
        );
        assert_eq!(
            pep440_parse("1.0_1-2")
                .unwrap()
                .cmp(&pep440_parse("1.0.1.post2").unwrap()),
            std::cmp::Ordering::Equal
        );
    }

    #[test]
    fn rpm_versions_translate_to_pep440() {
        // openSUSE spellings: `~` pre-release, `^` post-release, the
        // generator's repeated `^post`, letter suffixes as
        // pre-releases, epochs from the header.
        for (rpm, epoch, pep) in [
            ("1.0~rc1", None, "1.0rc1"),
            ("5.0~1", None, "5.0.dev1"),
            ("2.9^post0", None, "2.9.post0"),
            ("0.1.5a", None, "0.1.5a0"),
            ("2.18.0", None, "2.18"),
            ("1.0", Some(2), "2!1.0"),
        ] {
            let got = rpm_to_pep440(rpm, epoch).unwrap();
            let want = pep440_parse(pep).unwrap();
            assert_eq!(got.cmp(&want), std::cmp::Ordering::Equal, "{rpm}");
        }
        assert!(pep440_is_zero(&rpm_to_pep440("0", None).unwrap()));
        assert!(!pep440_is_zero(&rpm_to_pep440("0.0.1", None).unwrap()));
    }

    #[test]
    fn leftover_union_across_dist_infos_emits_once_per_dep() {
        // #481a: the reference evaluates the RPM requires against each
        // dist-info separately, so a dep declared in dist-info B still
        // fires from dist-info A's pass (gnuhealth: ~51 deps re-emitted
        // per dist-info). The union accounts for a dep declared
        // *anywhere* in the package, and a duplicated require string is
        // returned once.
        let reqs_a = PythonCheck::parse_requirements("alpha\nbeta\n", false, "3.12");
        let reqs_b = PythonCheck::parse_requirements("beta\ngamma\n", false, "3.12");
        let req_names: Vec<String> = [
            "python3-alpha",
            "python3-beta",
            "python3-gamma",
            "python3-delta",
            "python3-delta",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        let got = PythonCheck::leftover_require_strings(
            &req_names,
            &[(&reqs_a, "3.12"), (&reqs_b, "3.12")],
            &HashMap::new(),
        );
        assert_eq!(got, vec!["python3-delta".to_string()]);
    }

    #[test]
    fn leftover_union_keeps_per_dist_info_marker_versions() {
        // A dep declared only under a marker that does not hold for its
        // dist-info's python version is not accounted for, even in the
        // union; the same declaration with a holding marker is.
        let reqs = PythonCheck::parse_requirements(
            "Requires-Dist: old; python_version < \"3.0\"\nRequires-Dist: new; python_version >= \"3.0\"\n",
            true,
            "3.13",
        );
        let req_names: Vec<String> = ["python3-old", "python3-new"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let got =
            PythonCheck::leftover_require_strings(&req_names, &[(&reqs, "3.13")], &HashMap::new());
        assert_eq!(got, vec!["python3-old".to_string()]);
    }

    #[test]
    fn leftover_all_empty_dist_infos_stay_quiet() {
        // The no-declarations guard, union form: nothing declared
        // anywhere means no leftover evaluation at all.
        let req_names: Vec<String> = vec!["python3-anything".to_string()];
        let empty: Vec<Requirement> = Vec::new();
        assert!(
            PythonCheck::leftover_require_strings(&req_names, &[(&empty, "3.12")], &HashMap::new())
                .is_empty()
        );
        assert!(PythonCheck::leftover_require_strings(&req_names, &[], &HashMap::new()).is_empty());
    }

    #[test]
    fn scan_import_line_collects_module_paths() {
        let mut imports = HashSet::new();
        for line in [
            "import os, sys",
            "    import torch.nn as nn",
            "from cv2 import imread",
            "from pydantic_extra_types.color import Color",
            "from . import sibling",
            "from .local import thing",
            "import importlib",
            "# import commented_out",
            "x = 'import not_code'",
            "importlib.import_module('dynamic')",
            "from __future__ import annotations",
            // Tabs separate verbs and keywords like spaces do.
            "import\tfoo",
            "from\tbar import baz",
            "from bar\timport baz",
        ] {
            PythonCheck::scan_import_line(line, &mut imports);
        }
        let want: HashSet<String> = [
            "os",
            "sys",
            "torch.nn",
            "cv2",
            "cv2.imread",
            "pydantic_extra_types.color",
            "pydantic_extra_types.color.Color",
            "importlib",
            "__future__",
            "__future__.annotations",
            "foo",
            "bar",
            "bar.baz",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        assert_eq!(imports, want);
    }

    #[test]
    fn scan_imports_joins_parenthesised_from_imports() {
        // A multi-line parenthesised `from` import proves the
        // submodules on its continuation lines, not just the base
        // module: `azure.mgmt.network` must be recorded.
        use crate::pkg::pkgfile::PkgFile;
        let rpm = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let mut pkg = Pkg::open_no_extract(&rpm).expect("open fixture pkg");
        let write = |pkg: &Pkg, name: &str, content: &str| {
            let disk = pkg.dir_name().join(name.trim_start_matches('/'));
            std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
            std::fs::write(&disk, content).expect("test file");
            PkgFile {
                name: name.to_string(),
                ..Default::default()
            }
        };
        pkg.files = vec![write(
            &pkg,
            "/usr/lib/python3.13/site-packages/proofpkg/__init__.py",
            "from azure.mgmt import (\n    network,\n    resource\n)\n",
        )];
        let got = PythonCheck::scan_imports(&pkg);
        let want: HashSet<String> = ["azure.mgmt", "azure.mgmt.network", "azure.mgmt.resource"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(got, want);
    }

    #[test]
    fn module_paths_from_record_are_exact() {
        let record = "\
cv2/__init__.py,sha256=abc,123
cv2/cv2.abi3.so,,
numpy-2.0.dist-info/METADATA,,
yaml/__init__.py,,
yaml.py,,
../../usr/bin/opaque,,
data.txt,,
foo.egg-info/PKG-INFO,,
";
        let mut got = PythonCheck::module_paths_from_record(record);
        got.sort();
        assert_eq!(
            got,
            vec!["cv2".to_string(), "cv2.cv2".to_string(), "yaml".to_string()]
        );
    }

    #[test]
    fn module_paths_from_record_do_not_attest_shared_namespaces() {
        // An azure-mgmt-core RECORD attests `azure.mgmt.core` (and
        // its own submodule files) — never the shared `azure` /
        // `azure.mgmt` namespace directories, and never a sibling
        // subpackage like `azure.mgmt.network`.
        let record = "\
azure/mgmt/core/__init__.py,,
azure/mgmt/core/models.py,,
azure_mgmt_core-1.0.dist-info/METADATA,,
azure_mgmt_core-1.0.dist-info/RECORD,,
";
        let mut got = PythonCheck::module_paths_from_record(record);
        got.sort();
        assert_eq!(
            got,
            vec![
                "azure.mgmt.core".to_string(),
                "azure.mgmt.core.models".to_string()
            ]
        );
    }

    #[test]
    fn site_packages_module_paths_come_from_the_file_list() {
        // The python313-opencv shape: no dist-info, just a bare
        // extension module in site-packages — the file list is the only
        // attribution evidence. Deep files attest their exact path
        // only, not the shared namespace directories above them.
        use crate::pkg::pkgfile::PkgFile;
        let mut pkg = fixture_pkg_with_requires(&[]);
        let file = |name: &str| PkgFile {
            name: name.to_string(),
            ..Default::default()
        };
        pkg.files = vec![
            file("/usr/lib64/python3.13/site-packages/cv2.cpython-313-x86_64-linux-gnu.so"),
            file("/usr/lib/python3.13/site-packages/yaml/__init__.py"),
            file("/usr/lib/python3.13/site-packages/azure/mgmt/core/__init__.py"),
            file("/usr/lib/python3.13/site-packages/top.py"),
            file("/usr/lib/python3.13/site-packages/foo-1.0.dist-info/METADATA"),
            file("/usr/lib/python3.13/site-packages/__pycache__/top.cpython-313.pyc"),
            file("/usr/share/doc/readme.txt"),
        ];
        let mut got = PythonCheck::site_packages_module_paths(&pkg);
        got.sort();
        assert_eq!(
            got,
            vec![
                "azure.mgmt.core".to_string(),
                "cv2".to_string(),
                "top".to_string(),
                "yaml".to_string()
            ]
        );
    }

    #[test]
    fn egg_info_dist_name_strips_the_version() {
        assert_eq!(
            PythonCheck::egg_info_dist_name("/usr/lib/python3/site-packages/foo_bar-1.0.egg-info"),
            Some("foo_bar".to_string())
        );
        assert_eq!(
            PythonCheck::egg_info_dist_name("/x/setuptools-80.9.0.egg-info"),
            Some("setuptools".to_string())
        );
        assert_eq!(
            PythonCheck::egg_info_dist_name("/x/bare.egg-info"),
            Some("bare".to_string())
        );
    }

    #[test]
    fn pep503_and_package_key_normalisation() {
        assert_eq!(pep503("PyYAML"), "pyyaml");
        assert_eq!(pep503("opencv_python"), "opencv-python");
        assert_eq!(pep503("zope.interface"), "zope-interface");
        assert_eq!(PythonCheck::package_key("python313-opencv"), "opencv");
        assert_eq!(PythonCheck::package_key("python3-PyYAML"), "pyyaml");
        assert_eq!(
            PythonCheck::package_key("python-pydantic_extra_types"),
            "pydantic-extra-types"
        );
        assert_eq!(PythonCheck::package_key("gnuhealth"), "gnuhealth");
    }

    #[test]
    fn metadata_only_package_has_no_code() {
        // #481c: the azure umbrella shape — a dist-info and nothing else.
        use crate::pkg::pkgfile::PkgFile;
        let mut pkg = fixture_pkg_with_requires(&[]);
        let file = |name: &str| PkgFile {
            name: name.to_string(),
            ..Default::default()
        };
        pkg.files = vec![file(
            "/usr/lib/python3.13/site-packages/azure_mgmt-1.0.dist-info/METADATA",
        )];
        assert!(!PythonCheck::package_has_code(&pkg));
        pkg.files
            .push(file("/usr/lib/python3.13/site-packages/azure/__init__.py"));
        assert!(PythonCheck::package_has_code(&pkg));
        pkg.files = vec![file(
            "/usr/lib64/python3.13/lib-dynload/_ssl.cpython-313.so",
        )];
        assert!(PythonCheck::package_has_code(&pkg));
    }

    fn leftover_package(name: &str, imports: &[&str], candidates: &[&str]) -> LeftoverPackage {
        LeftoverPackage {
            name: name.to_string(),
            arch: "noarch".to_string(),
            imports: imports.iter().map(|s| s.to_string()).collect(),
            candidates: candidates.iter().map(|s| s.to_string()).collect(),
        }
    }

    fn after_checks_findings(check: &mut PythonCheck) -> Vec<(String, Level, String)> {
        use crate::color::Color;
        let config = Config::default();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.after_checks(&config, &mut out);
        let levels = out.result_levels().to_vec();
        out.results()
            .iter()
            .zip(levels)
            .map(|((name, line), level)| (name.clone(), level, line.clone()))
            .collect()
    }

    #[test]
    fn after_checks_suppresses_only_proven_leftovers() {
        // #481b: `torch` is proven by the exact name match (the code
        // imports `torch`), `opencv` by provider attribution (the code
        // imports `cv2`, which the run's provider metadata attributes
        // to the `opencv` provider key). `numba` has neither and fires.
        let config = Config::default();
        let mut check = PythonCheck::new(&config);
        check.leftover_packages.push(leftover_package(
            "python3-vllm",
            &["torch", "cv2"],
            &["python313-torch", "python313-opencv", "python313-numba"],
        ));
        check
            .provider_modules
            .push(("cv2".to_string(), "opencv".to_string()));
        let findings = after_checks_findings(&mut check);
        assert_eq!(findings.len(), 1, "unexpected findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-leftover-require");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python3-vllm.noarch: W: python-leftover-require python313-numba"
        );
    }

    #[test]
    fn after_checks_suppression_needs_the_import_itself() {
        // Provider metadata alone is not a proof: without an import of
        // the provider's module in this package's code, the leftover
        // keeps firing.
        let config = Config::default();
        let mut check = PythonCheck::new(&config);
        check.leftover_packages.push(leftover_package(
            "python3-consumer",
            &["unrelated"],
            &["python313-opencv"],
        ));
        check
            .provider_modules
            .push(("cv2".to_string(), "opencv".to_string()));
        let findings = after_checks_findings(&mut check);
        assert_eq!(findings.len(), 1, "unexpected findings: {findings:?}");
    }

    #[test]
    fn after_checks_merges_exported_worker_state() {
        // The parallel path: two workers each export their half of the
        // state; the merged main instance must decide exactly like a
        // single instance holding everything (the provider lives on the
        // other worker from the consumer).
        let config = Config::default();
        let mut worker_a = PythonCheck::new(&config);
        worker_a.leftover_packages.push(leftover_package(
            "python3-vllm",
            &["cv2"],
            &["python313-opencv"],
        ));
        let mut worker_b = PythonCheck::new(&config);
        worker_b
            .provider_modules
            .push(("cv2".to_string(), "opencv".to_string()));
        worker_b.leftover_packages.push(leftover_package(
            "python3-other",
            &[],
            &["python313-unproven"],
        ));

        let mut main = PythonCheck::new(&config);
        main.import_state(worker_a.export_state().expect("worker A exports"));
        main.import_state(worker_b.export_state().expect("worker B exports"));
        let findings = after_checks_findings(&mut main);
        assert_eq!(findings.len(), 1, "unexpected findings: {findings:?}");
        assert!(findings[0].2.contains("python313-unproven"));
    }

    #[test]
    fn extra_section_synthesis_prevents_false_missing_require() {
        // Emission-path test: `[extra]` sections in requires.txt must
        // synthesize `extra == "extra"` markers (matching
        // `importlib.metadata`). Without the marker, `w6extra` is treated
        // as a required dependency and falsely reported as missing.
        let content = "[extra]\nw6extra\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        assert_eq!(reqs.len(), 1);
        assert_eq!(
            reqs[0].marker.as_deref(),
            Some("extra == \"extra\""),
            "marker: {:?}",
            reqs[0].marker
        );
        // The RPM does NOT require python3-w6extra: no false positive.
        let findings = check_requirements_findings(&reqs, &[]);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");
    }

    #[test]
    fn extra_section_with_marker_combines_correctly() {
        // `[extra:marker]` must synthesize the section condition AND
        // `extra == "extra"` in one marker. Exact equality, not `contains`:
        // loose substring checks pass on wrongly parenthesized or reordered
        // combinations that drift from the reference's
        // `(marker) and extra == "extra"` form.
        let content = "[extra:python_version > \"3.8\"]\nw6extra\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        assert_eq!(reqs.len(), 1);
        assert_eq!(
            reqs[0].marker.as_deref(),
            Some("(python_version > \"3.8\") and extra == \"extra\""),
            "marker: {:?}",
            reqs[0].marker
        );
        // Emission path: the section condition holds for 3.12, but the
        // synthesized extra marker never does, so `w6extra` must not be
        // reported missing. If the combination dropped the extra part, the
        // false positive would fire here.
        let findings = check_requirements_findings(&reqs, &[]);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");
    }

    #[test]
    fn extra_section_with_marker_and_req_marker_uses_double_semicolon_form() {
        // plusky's #119 review nit: the reference
        // (`_convert_egg_info_reqs_to_simple_reqs`) appends the section
        // condition as a second `;`-part to the requirement verbatim, so a
        // requirement that already carries a marker yields
        // `w6extra; python_version > "3.9"; (sys_platform == "linux") and
        // extra == "extra"`. The port used to merge everything into one
        // `and`ed marker. The assert_eq pins the reference form (it fails on
        // the old merged form); the emission-path assertion below pins the
        // no-false-positive invariant (it fails if the extra term is
        // dropped). Exact equality, like the sibling tests.
        let content = "[extra:sys_platform == \"linux\"]\nw6extra; python_version > \"3.9\"\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        assert_eq!(reqs.len(), 1);
        assert_eq!(
            reqs[0].marker.as_deref(),
            Some("python_version > \"3.9\"; (sys_platform == \"linux\") and extra == \"extra\""),
            "marker: {:?}",
            reqs[0].marker
        );
        // Emission path: the synthesized extra marker never holds, so
        // `w6extra` must not be reported missing.
        let findings = check_requirements_findings(&reqs, &[]);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");
    }

    #[test]
    fn extra_section_req_marker_keeps_section_condition_separate() {
        // Sibling arm: `[extra]` (no section marker) with a requirement that
        // already carries a marker. The reference yields
        // `w6extra; python_version > "3.9"; extra == "extra"`, not one merged
        // `and`ed marker.
        let content = "[extra]\nw6extra; python_version > \"3.9\"\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        assert_eq!(reqs.len(), 1);
        assert_eq!(
            reqs[0].marker.as_deref(),
            Some("python_version > \"3.9\"; extra == \"extra\""),
            "marker: {:?}",
            reqs[0].marker
        );
        let findings = check_requirements_findings(&reqs, &[]);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");
    }

    #[test]
    fn extras_with_version_specifier_parse_correctly() {
        // Issue #382: `Twisted[tls]>=14.0` must yield extras `["tls"]`,
        // not `["tls]>=14.0"]`.
        let req = PythonCheck::split_marker("Twisted[tls]>=14.0");
        assert_eq!(req.name, "Twisted");
        assert_eq!(req.extras, vec!["tls".to_string()]);
        let req = PythonCheck::split_marker("jsonschema[format-nongpl]>=4.18.0");
        assert_eq!(req.extras, vec!["format-nongpl".to_string()]);
    }

    #[test]
    fn string_marker_keys_evaluate_against_their_own_pin() {
        for (var, pinned) in [
            ("extra", ""),
            ("os_name", "posix"),
            ("platform_system", "Linux"),
            ("sys_platform", "linux"),
        ] {
            assert_eq!(
                PythonCheck::eval_marker_expr_opt(&format!("{var} == '{pinned}'"), "3.12", ""),
                Some(true),
                "own-var atom must hold for {var}"
            );
            assert_eq!(
                PythonCheck::eval_marker_expr_opt(&format!("{var} == 'no-such-value'"), "3.12", ""),
                Some(false),
                "other value must not hold for {var}"
            );
        }
    }

    #[test]
    fn sys_platform_darwin_does_not_hold_on_linux() {
        // Issue #382: `sys_platform == "darwin"` must not hold on Linux.
        assert!(!PythonCheck::marker_holds(
            "sys_platform == 'darwin'",
            "3.13"
        ));
        assert!(!PythonCheck::marker_holds(
            "sys_platform == \"darwin\"",
            "3.13"
        ));
        assert!(!PythonCheck::marker_holds(
            "sys_platform == 'emscripten'",
            "3.13"
        ));
        assert!(PythonCheck::marker_holds("sys_platform == 'linux'", "3.13"));
        assert!(PythonCheck::marker_holds("sys_platform != 'win32'", "3.13"));
        assert!(!PythonCheck::marker_holds(
            "sys_platform == 'win32'",
            "3.13"
        ));
    }

    #[test]
    fn boolean_markers_evaluate_fully() {
        // Issue #382: `marker_holds` must evaluate the whole boolean
        // expression, not just the first atom.
        assert!(!PythonCheck::marker_holds(
            "python_version >= \"3.0\" and python_version < \"3.11\"",
            "3.13"
        ));
        assert!(PythonCheck::marker_holds(
            "python_version >= \"3.0\" and python_version < \"3.14\"",
            "3.13"
        ));
        assert!(!PythonCheck::marker_holds(
            "sys_platform == \"win32\" and python_version >= \"3.8\"",
            "3.13"
        ));
    }

    #[test]
    fn python_version_in_marker() {
        // Issue #382: `python_version in "..."` must be evaluated.
        assert!(!PythonCheck::marker_holds(
            "python_version in \"2.6 2.7 3.2 3.3\"",
            "3.13"
        ));
        assert!(PythonCheck::marker_holds(
            "python_version in \"3.13 3.14\"",
            "3.13"
        ));
    }

    #[test]
    fn extras_match_subpackage_requires() {
        // Issue #382: `Twisted[tls]` must match `python313-Twisted-tls`.
        let req = PythonCheck::split_marker("Twisted[tls]>=14.0");
        let req_names = vec!["python313-Twisted-tls >= 14.0.0".to_string()];
        assert!(PythonCheck::require_satisfied(&req_names, &req, &[]));
        // And `dask[array]` must match `python313-dask-array`.
        let req = PythonCheck::split_marker("dask[array]>=2022.2.0");
        let req_names = vec!["python313-dask-array >= 2022.2.0".to_string()];
        assert!(PythonCheck::require_satisfied(&req_names, &req, &[]));
    }

    #[test]
    fn strip_strings_and_comments_blanks_literals_and_comments() {
        let src = "import os  # import in_comment\nx = \"import in_string\"\n'''import in_docstring\nstill string: import in_docstring2'''\nimport sys\n";
        let code = strip_strings_and_comments(src);
        assert!(!code.contains("in_comment"), "cleaned: {code:?}");
        assert!(!code.contains("in_string"), "cleaned: {code:?}");
        assert!(!code.contains("in_docstring"), "cleaned: {code:?}");
        assert!(code.contains("import os"), "cleaned: {code:?}");
        assert!(code.contains("import sys"), "cleaned: {code:?}");
        assert_eq!(code.matches('\n').count(), src.matches('\n').count());
        // An escaped quote does not terminate the literal, raw or not.
        let src = "x = \"a\\\" import nope\"\nimport real\n";
        let code = strip_strings_and_comments(src);
        assert!(!code.contains("nope"), "cleaned: {code:?}");
        assert!(code.contains("import real"), "cleaned: {code:?}");
        let src = "x = r\"a\\\" import nope\"\nimport real\n";
        let code = strip_strings_and_comments(src);
        assert!(!code.contains("nope"), "cleaned: {code:?}");
        assert!(code.contains("import real"), "cleaned: {code:?}");
        // A hash inside a string is not a comment; a quote inside a
        // comment does not open a string.
        let src = "x = \"# not a comment\"  # don't\nimport real\n";
        let code = strip_strings_and_comments(src);
        assert!(code.contains("import real"), "cleaned: {code:?}");
        assert!(!code.contains("not a comment"), "cleaned: {code:?}");
    }

    #[test]
    fn scan_imports_ignores_strings_comments_and_doc_files() {
        // plusky's PR #489 repro, second half: an `import` inside a
        // docstring example and one in a `/usr/share/doc` demo file
        // used to count as proof of use. Neither is the package's
        // code; only the real imports below may be recorded.
        use crate::pkg::pkgfile::PkgFile;
        let rpm = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let mut pkg = Pkg::open_no_extract(&rpm).expect("open fixture pkg");
        let write = |pkg: &Pkg, name: &str, content: &str| {
            let disk = pkg.dir_name().join(name.trim_start_matches('/'));
            std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
            std::fs::write(&disk, content).expect("test file");
            PkgFile {
                name: name.to_string(),
                ..Default::default()
            }
        };
        pkg.files = vec![
            write(
                &pkg,
                "/usr/lib/python3.13/site-packages/proofpkg/__init__.py",
                "\"\"\"Usage example:\n\n    import torch\n\"\"\"\n# import commented_out\nimport requests\ns = \"import in_string\"\nfrom azure.mgmt import network\n",
            ),
            write(
                &pkg,
                "/usr/share/doc/python3-proofpkg/demo.py",
                "import doc_only\n",
            ),
        ];
        let got = PythonCheck::scan_imports(&pkg);
        let want: HashSet<String> = ["requests", "azure.mgmt", "azure.mgmt.network"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(got, want);
    }

    #[test]
    fn dist_module_paths_top_level_attests_only_itself() {
        // With no `RECORD`, a dist-info's `top_level.txt` attests
        // exactly the names it lists — the shared namespace top level
        // and nothing below it.
        use crate::pkg::pkgfile::PkgFile;
        let rpm = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let mut pkg = Pkg::open_no_extract(&rpm).expect("open fixture pkg");
        let dir = "/usr/lib/python3.13/site-packages/azure_mgmt_core-1.0.dist-info";
        let disk = pkg
            .dir_name()
            .join(format!("{}/top_level.txt", dir.trim_start_matches('/')));
        std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
        std::fs::write(&disk, "azure\n").expect("test file");
        pkg.files = vec![PkgFile {
            name: format!("{dir}/top_level.txt"),
            ..Default::default()
        }];
        let di = DistInfo {
            reqs: Vec::new(),
            python_version: "3.13".to_string(),
            dir: dir.to_string(),
            dist_name: Some("azure-mgmt-core".to_string()),
            metadata_version: None,
        };
        assert_eq!(
            PythonCheck::dist_module_paths(&pkg, &di),
            vec!["azure".to_string()]
        );
    }

    #[test]
    fn after_checks_suppression_uses_exact_module_paths() {
        // Provider attribution is by exact module path: `PIL.Image`
        // is attributed to `pillow` and suppresses it, while the
        // `azure` top level attributed to `azure-mgmt-core` does not
        // suppress anything for an import of `azure.mgmt.network`.
        let config = Config::default();
        let mut check = PythonCheck::new(&config);
        check.leftover_packages.push(leftover_package(
            "python3-consumer",
            &["azure.mgmt.network", "PIL.Image"],
            &["python3-azure-mgmt-core", "python3-pillow"],
        ));
        check
            .provider_modules
            .push(("azure".to_string(), "azure-mgmt-core".to_string()));
        check
            .provider_modules
            .push(("azure.mgmt.core".to_string(), "azure-mgmt-core".to_string()));
        check
            .provider_modules
            .push(("PIL.Image".to_string(), "pillow".to_string()));
        let findings = after_checks_findings(&mut check);
        assert_eq!(findings.len(), 1, "unexpected findings: {findings:?}");
        assert!(findings[0].2.contains("python3-azure-mgmt-core"));
    }

    #[test]
    fn after_checks_top_level_name_proves_submodule_imports() {
        // The fastmcp shape: the code imports submodules of the
        // dependency's own module tree (`starlette.routing`,
        // `starlette.requests`) and the provider is not part of the
        // run. The dependency's name *is* the top-level module name,
        // so the imports prove it — unlike a shared namespace, where
        // the top level is nobody's name.
        let config = Config::default();
        let mut check = PythonCheck::new(&config);
        check.leftover_packages.push(leftover_package(
            "python3-fastmcp-slim",
            &[
                "starlette.routing",
                "starlette.requests",
                "packaging.version",
            ],
            &["python313-starlette", "python313-packaging"],
        ));
        let findings = after_checks_findings(&mut check);
        assert!(findings.is_empty(), "unexpected findings: {findings:?}");
    }

    #[test]
    fn leftover_namespace_import_is_not_proof_for_sibling_dist() {
        // plusky's PR #489 repro, end to end: the consumer imports
        // `azure.mgmt.network`; the only azure provider in the run is
        // `azure-mgmt-core`, whose `top_level.txt` lists the shared
        // `azure` namespace. That must not silence the consumer's
        // undeclared `python3-azure-mgmt-core` require. The sibling
        // consumer importing `azure.mgmt.core` itself is genuinely
        // proven and stays quiet.
        use crate::color::Color;
        use crate::pkg::pkgfile::PkgFile;
        let rpm = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let write = |pkg: &Pkg, name: &str, content: &str| {
            let disk = pkg.dir_name().join(name.trim_start_matches('/'));
            std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
            std::fs::write(&disk, content).expect("test file");
            PkgFile {
                name: name.to_string(),
                ..Default::default()
            }
        };
        let mkpkg = |name: &str, req_names: &[&str]| {
            let mut pkg = Pkg::open_no_extract(&rpm).expect("open fixture pkg");
            pkg.name = name.to_string();
            pkg.arch = "noarch".to_string();
            pkg.req_names = req_names.iter().map(|s| s.to_string()).collect();
            pkg
        };
        let config = Config::default();
        let mut check = PythonCheck::new(&config);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();

        // Provider: python3-azure-mgmt-core.
        let mut provider = mkpkg("python3-azure-mgmt-core", &[]);
        let di = "/usr/lib/python3.13/site-packages/azure_mgmt_core-1.0.dist-info";
        provider.files = vec![
            write(
                &provider,
                &format!("{di}/METADATA"),
                "Metadata-Version: 2.1\nName: azure-mgmt-core\nVersion: 1.0\n",
            ),
            write(
                &provider,
                &format!("{di}/RECORD"),
                "azure/mgmt/core/__init__.py,,\nazure/mgmt/core/models.py,,\n",
            ),
            write(&provider, &format!("{di}/top_level.txt"), "azure\n"),
            write(
                &provider,
                "/usr/lib/python3.13/site-packages/azure/mgmt/core/__init__.py",
                "",
            ),
            write(
                &provider,
                "/usr/lib/python3.13/site-packages/azure/mgmt/core/models.py",
                "",
            ),
        ];
        check.check_binary(&provider, &config, &mut out);

        // Consumer A: declares azure-mgmt-network, also requires
        // azure-mgmt-core, imports azure.mgmt.network only.
        let mut a = mkpkg(
            "python3-consumer-a",
            &["python3-azure-mgmt-network", "python3-azure-mgmt-core"],
        );
        let di_a = "/usr/lib/python3.13/site-packages/consumer_a-1.0.dist-info";
        a.files = vec![
            write(
                &a,
                &format!("{di_a}/METADATA"),
                "Metadata-Version: 2.1\nName: consumer-a\nVersion: 1.0\nRequires-Dist: azure-mgmt-network\n",
            ),
            write(
                &a,
                "/usr/lib/python3.13/site-packages/consumer_a/__init__.py",
                "import azure.mgmt.network\n",
            ),
        ];
        check.check_binary(&a, &config, &mut out);

        // Consumer B: declares requests, also requires
        // azure-mgmt-core, imports azure.mgmt.core itself.
        let mut b = mkpkg(
            "python3-consumer-b",
            &["python3-requests", "python3-azure-mgmt-core"],
        );
        let di_b = "/usr/lib/python3.13/site-packages/consumer_b-1.0.dist-info";
        b.files = vec![
            write(
                &b,
                &format!("{di_b}/METADATA"),
                "Metadata-Version: 2.1\nName: consumer-b\nVersion: 1.0\nRequires-Dist: requests\n",
            ),
            write(
                &b,
                "/usr/lib/python3.13/site-packages/consumer_b/__init__.py",
                "import azure.mgmt.core\n",
            ),
        ];
        check.check_binary(&b, &config, &mut out);

        let findings = after_checks_findings(&mut check);
        assert_eq!(findings.len(), 1, "unexpected findings: {findings:?}");
        let (name, level, line) = &findings[0];
        assert_eq!(name, "python-leftover-require");
        assert_eq!(*level, Level::Warning);
        assert_eq!(
            line,
            "python3-consumer-a.noarch: W: python-leftover-require python3-azure-mgmt-core"
        );
    }

    #[test]
    fn reset_clears_provider_suppression_between_packages() {
        // Worker resets between packages; provider metadata from A must
        // not suppress B's leftover. Without the reset B's opencv stays
        // quiet via A's cv2.
        use crate::color::Color;
        use crate::pkg::pkgfile::PkgFile;
        let rpm = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let write = |pkg: &Pkg, name: &str, content: &str| {
            let disk = pkg.dir_name().join(name.trim_start_matches('/'));
            std::fs::create_dir_all(disk.parent().unwrap()).expect("test dirs");
            std::fs::write(&disk, content).expect("test file");
            PkgFile {
                name: name.to_string(),
                ..Default::default()
            }
        };
        let mkpkg = |name: &str, req_names: &[&str]| {
            let mut pkg = Pkg::open_no_extract(&rpm).expect("open fixture pkg");
            pkg.name = name.to_string();
            pkg.arch = "noarch".to_string();
            pkg.req_names = req_names.iter().map(|s| s.to_string()).collect();
            pkg
        };
        let config = Config::default();
        let mut check = PythonCheck::new(&config);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();

        let mut provider = mkpkg("python313-opencv", &[]);
        provider.files = vec![PkgFile {
            name: "/usr/lib64/python3.13/site-packages/cv2.cpython-313-x86_64-linux-gnu.so"
                .to_string(),
            ..Default::default()
        }];
        check.check_binary(&provider, &config, &mut out);
        check.reset();

        let mut consumer = mkpkg("python3-consumer", &["python3-foo", "python3-opencv"]);
        let di = "/usr/lib/python3.13/site-packages/consumer-1.0.dist-info";
        consumer.files = vec![
            write(
                &consumer,
                &format!("{di}/METADATA"),
                "Metadata-Version: 2.1\nName: consumer\nVersion: 1.0\nRequires-Dist: foo\n",
            ),
            write(
                &consumer,
                "/usr/lib/python3.13/site-packages/consumer/__init__.py",
                "import cv2\n",
            ),
        ];
        check.check_binary(&consumer, &config, &mut out);

        let findings = after_checks_findings(&mut check);
        assert_eq!(findings.len(), 1, "unexpected findings: {findings:?}");
        assert!(
            findings[0].2.contains("python3-opencv"),
            "findings: {findings:?}"
        );
    }
}
