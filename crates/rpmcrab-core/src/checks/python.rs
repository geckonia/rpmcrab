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

/// Find the byte index of a top-level `and`/`or` operator, skipping quoted
/// strings and parenthesized groups.
fn find_top_level(expr: &str, op: &str) -> Option<usize> {
    let mut depth = 0;
    let mut in_quote: Option<char> = None;
    let bytes = expr.as_bytes();
    let op_bytes = op.as_bytes();
    let mut i = 0;
    while i + op_bytes.len() <= bytes.len() {
        let c = bytes[i] as char;
        if let Some(q) = in_quote {
            if c == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if c == '"' || c == '\'' {
            in_quote = Some(c);
            i += 1;
            continue;
        }
        if c == '(' {
            depth += 1;
        } else if c == ')' {
            depth -= 1;
        }
        if depth == 0 && &bytes[i..i + op_bytes.len()] == op_bytes {
            let before = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
            let after = i + op_bytes.len() >= bytes.len()
                || !bytes[i + op_bytes.len()].is_ascii_alphanumeric();
            if before && after {
                return Some(i);
            }
        }
        i += 1;
    }
    None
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
        python_version: &str,
    ) -> Vec<Requirement> {
        if is_metadata {
            // The Requires-Dist fields of the header block, read
            // through the shared header helper: field names match
            // case-insensitively, the block ends at the first blank
            // line, and folded continuation lines are not headers.
            return Self::metadata_headers(content, "Requires-Dist")
                .iter()
                .map(|req| Self::split_marker(req))
                .collect();
        }
        let mut out = Vec::new();
        let mut section: Option<String> = None;
        for line in content.lines() {
            let line = line.trim();
            // requires.txt: sections like `[section]`, `[section:marker]`,
            // or `[:marker]`. The reference (`importlib.metadata`) synthesizes
            // `extra == "<section>"` markers for named sections.
            if line.starts_with('[') && line.ends_with(']') {
                let inner = &line[1..line.len() - 1];
                section = Some(inner.to_string());
                continue;
            }
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            // Skip section-gated requirements with unmet markers.
            if let Some(sec) = &section
                && sec.starts_with(':')
                && !Self::marker_holds(&sec[1..], python_version)
            {
                continue;
            }
            let mut req = Self::split_marker(line);
            // Synthesize `extra == "<section>"` for named sections, matching
            // `importlib.metadata`: `[extra]` → `extra == "extra"`,
            // `[extra:marker]` → `(marker) and extra == "extra"`.
            if let Some(sec) = &section
                && !sec.starts_with(':')
            {
                let (name, marker) = match sec.split_once(':') {
                    Some((n, m)) => (n, Some(m)),
                    None => (sec.as_str(), None),
                };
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
            out.push(req);
        }
        out
    }

    /// Split `name[extras]; marker` into its parts, keeping the version
    /// specifier: `foo[bar]>=1.0` -> name `foo`, extras `["bar"]`,
    /// specifier `">=1.0"`.
    fn split_marker(req: &str) -> Requirement {
        let mut parts = req.splitn(2, ';');
        let head = parts.next().unwrap_or("").trim();
        let (name, extras, specifier) = Self::split_head(head);
        let marker = parts.next().map(|m| m.trim().to_string());
        Requirement {
            name,
            marker,
            extras,
            specifier,
        }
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
        for line in content.lines().take_while(|l| !l.trim().is_empty()) {
            if line.starts_with([' ', '\t']) {
                if let Some((_, value)) = fields.last_mut() {
                    value.push(' ');
                    value.push_str(line.trim());
                }
                continue;
            }
            if let Some((name, value)) = line.split_once(':') {
                fields.push((name.trim().to_string(), value.trim().to_string()));
            }
        }
        fields
            .into_iter()
            .filter(|(name, _)| name.eq_ignore_ascii_case(field))
            .map(|(_, value)| value)
            .filter(|v| !v.is_empty())
            .collect()
    }

    /// Split a requirement head (`name[extras]specifier`) into the name,
    /// the extras and the raw version specifier. The name ends at the
    /// first specifier/bracket character (the historical charset
    /// split); extras live between `[` and the first `]`; the version
    /// specifier follows the closing bracket (`Twisted[tls]>=14.0`), so
    /// split on `]` instead of trimming a trailing one that may not be
    /// there.
    fn split_head(head: &str) -> (String, Vec<String>, String) {
        let name_end = head.find(|c| "<>=!~ [(,".contains(c)).unwrap_or(head.len());
        let name = head[..name_end].trim().to_string();
        // A spaced head (`name [extra] >= 1`) leaves the bracket
        // behind the space: trim before testing for it, or the
        // extras are silently dropped (#1177 item 3).
        let mut rest = head[name_end..].trim_start();
        let mut extras = Vec::new();
        if let Some(bracketed) = rest.strip_prefix('[') {
            let (extra_part, after) = match bracketed.split_once(']') {
                Some((e, a)) => (e, a),
                None => (bracketed, ""),
            };
            extras = extra_part
                .split(',')
                .map(|e| e.trim().to_string())
                .filter(|e| !e.is_empty())
                .collect();
            rest = after;
        }
        let mut specifier = rest.trim().to_string();
        // The legacy parenthesised form: `name (>=1.0)`.
        if specifier.len() >= 2 && specifier.starts_with('(') && specifier.ends_with(')') {
            specifier = specifier[1..specifier.len() - 1].trim().to_string();
        }
        (name, extras, specifier)
    }

    /// Evaluate the common environment markers. Unknown markers are treated
    /// as holding (the reference evaluates the full PEP 508 environment; we
    /// cover `python_version`, `sys_platform`, `os_name`, `platform_system`,
    /// and `extra`).
    ///
    /// For the missing-requirement check the reference skips any requirement
    /// whose marker mentions `extra` (`'extra' in str(req.marker)`), so an
    /// extra marker never holds here.
    fn marker_holds(marker: &str, python_version: &str) -> bool {
        let marker = marker.trim();
        // A `;` outside quotes never occurs in a valid marker (see
        // `marker_holds_leftover`): the egg-info section synthesis
        // stores a `;`-joined remainder verbatim, and the reference
        // drops it as InvalidRequirement. Without this the evaluator
        // would cherry-pick one comparison out of the joined string
        // and ignore the rest. A `;` inside a quoted value
        // (`sys_platform != 'a;b'`) is just a value, not a separator.
        if Self::strip_quoted_spans(marker).contains(';') {
            return false;
        }
        // `extra == "..."` means an optional dependency: skip it.
        // The reference skips any requirement whose marker mentions
        // `extra`, checked on the decoded marker text (see
        // `marker_mentions_extra`).
        if marker_mentions_extra(marker) {
            return false;
        }
        // Evaluate the full boolean expression (`and`/`or`), not just
        // the first atom: e.g. `python_version >= "3.0" and
        // python_version < "3.11"` must be false on 3.13. (There is
        // no unary `not` in PEP 508; see `eval_marker_expr_opt`.)
        Self::eval_marker_expr(marker, python_version, "")
    }

    /// Detect a malformed marker: unbalanced parentheses or unterminated
    /// quotes. The reference (`packaging`) is fail-closed on these
    /// (`InvalidRequirement` drops the requirement); we return false.
    fn is_malformed_marker(expr: &str) -> bool {
        let mut depth = 0;
        let mut in_quote: Option<char> = None;
        for c in expr.chars() {
            if let Some(q) = in_quote {
                if c == q {
                    in_quote = None;
                }
                continue;
            }
            match c {
                '"' | '\'' => in_quote = Some(c),
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth < 0 {
                        return true;
                    }
                }
                _ => {}
            }
        }
        depth != 0 || in_quote.is_some()
    }

    /// Evaluate a single non-boolean marker comparison (no `and`/`or`/`not`),
    /// failing closed on an invalid one (see [`Self::marker_atom_holds_opt`]).
    /// Test-only: production evaluation goes through [`Self::eval_marker_expr`].
    #[cfg(test)]
    fn marker_atom_holds(atom: &str, python_version: &str, extra: &str) -> bool {
        Self::marker_atom_holds_opt(atom, python_version, extra).unwrap_or(false)
    }

    /// The tri-state form of the single-comparison evaluator: `None` when the atom
    /// is invalid — a malformed marker, or a `python_version` comparison whose
    /// quoted operand is not a PEP 440 version — so `not` and the boolean
    /// connectives propagate the invalidity instead of negating or joining a
    /// fail-closed `false`. The reference evaluates markers with the full PEP
    /// 508 environment, pinning `os_name='posix'` and `platform_system='Linux'`
    /// (`PythonCheck.py:139-143`); the port mirrors that for the keys it
    /// knows and fails closed for the remaining `default_environment()`
    /// keys (ledgered in divergences.toml). A variable that is not a PEP
    /// 508 environment key is invalid, not holding: `packaging` rejects
    /// the marker outright (UndefinedEnvironmentName), so the atom
    /// returns `None` (see [`Self::bare_var_operands_are_recognized`]).
    fn marker_atom_holds_opt(atom: &str, python_version: &str, extra: &str) -> Option<bool> {
        let atom = atom.trim();
        // Normalize `packaging`'s legacy variable spellings to their
        // canonical names first, so every dispatch below sees the
        // canonical name: `sys.platform` would otherwise fall through
        // to the unknown-variable policy and hold (plusky CR 6400524969
        // follow-up).
        let normalized = Self::normalize_legacy_var_aliases(atom);
        let atom = normalized.as_ref();
        if Self::is_malformed_marker(atom) {
            return None;
        }
        // An atom must be exactly one comparison, `operand op operand`
        // with bare-variable or quoted-string operands: anything else
        // (a `not(` glued to its operand, a trailing word after a
        // complete comparison, a bare variable, an empty side of `and`
        // / `or`) is not a PEP 508 comparison at all — `packaging`
        // rejects the whole marker there. The evaluators below search
        // their patterns as substrings, so without this gate they
        // would cherry-pick the embedded comparison out of the
        // malformed atom and return a definite value for it.
        static ATOM_SHAPE_RE: OnceLock<Regex> = OnceLock::new();
        let atom_shape_re = ATOM_SHAPE_RE.get_or_init(|| {
            Regex::new(
                r#"^\s*(?:[A-Za-z_][A-Za-z0-9_.]*|"[^"]*"|'[^']*')\s*(===|~=|==|!=|<=|>=|<|>|\bin\b|not\s+in)\s*(?:[A-Za-z_][A-Za-z0-9_.]*|"[^"]*"|'[^']*')\s*$"#,
            )
            .expect("static regex")
        });
        if !atom_shape_re.is_match(atom).unwrap_or(false) {
            return None;
        }
        // Reject unrecognized bare names: after alias normalization
        // every bare-variable operand must be a PEP 508 environment
        // key — `packaging` rejects an unknown name outright
        // (UndefinedEnvironmentName), so the atom is invalid, not
        // holding (plusky CR 6401833728 comment 2). The operator
        // keywords are not operands either: `not` / `in` / `and` /
        // `or` in an operand position, glued or spaced
        // (`python_full_version ==not`, `in==platform_version`), is
        // a syntax error there, while the quoted `'in'` is a value
        // (plusky CR 6405197909 comment 1). This runs before the
        // dispatchers and before the fail-closed loop below, so an
        // unrecognized name is invalid even beside an unevaluated
        // key (`python_full_version == foo`).
        if !Self::bare_var_operands_are_recognized(atom) {
            return None;
        }
        // python_version comparisons, e.g. `python_version < "3.10"`.
        static PV_RE: OnceLock<Regex> = OnceLock::new();
        let pv_re = PV_RE.get_or_init(|| {
            // The quoted operand is captured through its matching
            // delimiter (see QUOTED_STR) and the match must run to
            // the end of the atom: `["']([^"']*)["']` stops at the
            // other quote, so `== "3.12'x"` captured `3.12` and
            // compared that (plusky CR 6400524969 comment 2).
            Regex::new(&format!(
                r#"^python_version\s*(===|~=|==|!=|<=|>=|<|>)\s*{Q}\s*$"#,
                Q = QUOTED_STR
            ))
            .expect("static regex")
        });
        if let Some(caps) = pv_re.captures(atom).ok().flatten() {
            let op = caps.get(1).map(|m| m.as_str()).unwrap_or("");
            // A malformed escape makes the atom invalid, not a
            // definite value (see `decode_marker_string`).
            let want = quoted_capture(&caps, 2)?;
            let want = want.as_ref();
            // PEP 440 specifier semantics: the operator and the
            // operand are evaluated together. `==` / `!=` take a `.*`
            // prefix operand (`python_version == '3.*'` holds on
            // 3.12, `!= '2.*'` too); `~=` is a compatible release
            // (`~= '3.10'` is `>= 3.10, == 3.*`); `===` is raw
            // string equality. An operand that is not a valid
            // specifier for the operator (a `.*` operand for an
            // ordering operator, a local segment, a non-version)
            // falls back to `packaging`'s `_operators` table (see
            // below), not to invalidity — only `~=` has no entry
            // there, so only `~=` fails closed.
            if op == "~=" {
                return Self::compatible_release_holds(python_version, want);
            }
            if op == "===" {
                // `Specifier("===3.12 ")` strips surrounding
                // whitespace, so `=== '3.12 '` holds on 3.12 (OCR
                // LOW on 01a6ed77, verified against packaging
                // 26.3). But whitespace INSIDE the operand makes the
                // specifier invalid (`Specifier("===3. 12")` raises
                // InvalidSpecifier, so `packaging` raises
                // UndefinedComparison and the whole marker is
                // invalid) - return `None` there instead of a
                // definite false, or an `or` branch that holds
                // would be joined to it (`python_version === '3. 12'
                // or python_version == '3.12'` is invalid in
                // `packaging`, not true; OCR NO-GO on 8fc9da04).
                // The reversed form needs no gate: there the quoted
                // value is the candidate and is compared as-is
                // (`'3.12 ' === python_version` and `'3. 12' ===
                // python_version` are both definite false in
                // `packaging`).
                // `;` and `)` are refused the same way: the
                // `Specifier` regex takes everything except
                // whitespace, `;` (the marker separator) and `)`
                // (the closing paren), so `=== 'bad;value'` and
                // `=== 'bad)'` are UndefinedComparison in
                // `packaging` (plusky CR 6403297782 comment 2).
                if !Self::arbitrary_equality_operand_is_valid(want) {
                    return None;
                }
                return Some(python_version == want.trim());
            }
            // Trim specifier whitespace before recognizing wildcards
            // (plusky CR 6399014876 comment 1): a trailing space
            // (`== '3.* '`) defeats `strip_suffix` before the version
            // parser can trim it, so the prefix match never runs. The
            // original `want` is kept for the string fallback below —
            // only the wildcard recognition uses the trimmed form.
            let want_trimmed = want.trim();
            if let Some(prefix) = want_trimmed.strip_suffix(".*") {
                if op != "==" && op != "!=" {
                    // An ordering operator with a `.*` operand is not
                    // a valid specifier: `packaging`'s `_operators`
                    // fall-through gives string equality for `<=` /
                    // `>=` and a definite false for `<` / `>` — and
                    // the operand cannot equal the environment value
                    // (a valid version), so both are false here.
                    return Some(match op {
                        "<=" | ">=" => python_version == want,
                        _ => false,
                    });
                }
                // An unparsable candidate is a definite false — but
                // only for a VALID prefix specifier. For an invalid
                // prefix (`'garbage.*'`, `'.*'`, `'3.12a1.*'`,
                // `'3.12.post1.*'`, `'3.12+foo.*'`) the specifier is
                // invalid, so `packaging` falls back to the string
                // operators (`!=` holds at env `garbage`). The env
                // check is a full parse: a two-`+` env is not a
                // version either. Only the `==` / `!=` prefix path
                // reaches here — ordering operators with a `.*`
                // operand returned above, and their string fallback
                // already gives false.
                if pep440_prefix_is_valid(prefix)
                    && pep440_parse_with_local(python_version).is_none()
                {
                    return Some(false);
                }
                // Only a strictly-valid prefix takes the prefix match:
                // a `_` prefix (`== '3_12.*'`) is not a valid specifier
                // for `packaging`, so it falls through to the string
                // operators below instead of matching leniently (plusky
                // CR 6399014876 comment 2: strict specifier validity
                // before comparing; RPM `_` normalisation stays out of
                // metadata operands).
                if pep440_prefix_is_valid(prefix)
                    && let Some(holds) = Self::version_prefix_holds(python_version, prefix)
                {
                    return Some(if op == "==" { holds } else { !holds });
                }
                // Not a valid prefix specifier (an empty prefix, a
                // local segment, a non-version prefix): `packaging`
                // falls back to the string operators — `==` / `!=`
                // compare the strings as written (`!= '.*'` holds,
                // `== '.*'` does not).
                return Some(if op == "==" {
                    python_version == want
                } else {
                    python_version != want
                });
            }
            // A local segment (`'3.12+foo'`) or a non-version operand
            // (`'3.x'`, `'garbage'`, `'3.'`) is not a valid specifier
            // for this operator, so `packaging` falls back to its
            // `_operators` table — string equality for `==` / `<=` /
            // `>=`, string inequality for `!=`, and a definite false
            // for `<` / `>`. (An ordering specifier with a local
            // version is invalid, so the ordering ops with a local
            // operand fall back to the string operators; `==` / `!=`
            // with a local operand are valid specifiers, so they
            // compare with the local segment kept below —
            // `== '3.12+foo'` holds at env `3.12.0+foo`.) Returning
            // the definite value rather
            // than `None` matters: an invalid specifier must not
            // poison an `or` / `and` branch that holds
            // (`python_version > '3.*' or python_version == '3.12'`
            // holds in `packaging`). `~=` has no `_operators`
            // entry, so it stays invalid (`None`) above. The `+`
            // guard is needed because `compare_versions` strips
            // local segments (`#1024`), which is right for the
            // reversed form but wrong here.
            // Strict specifier validity for the metadata operand
            // (plusky CR 6399014876 comment 2): the quoted operand
            // comes from Python metadata, where `_` is not a version
            // separator — `packaging` rejects `3_12` / `3.12_1` as
            // InvalidVersion — so the port's lenient RPM parse (`_` ->
            // `.`, `1.0_1` is real in RPM versions) must not run
            // here. An operand that is not a strictly valid specifier
            // falls back to the string operators, exactly like the
            // other invalid-specifier rows the
            // invalid-specifier test pins (`==` / `<=` / `>=` string
            // equality, `!=` string inequality, `<` / `>` definite
            // false). The environment value keeps its lenient
            // handling: it is not a metadata operand. This runs
            // before the exclusion guard below, whose lenient parses
            // must not see an invalid operand either.
            if pep440_parse_strict(want).is_none() {
                return Some(match op {
                    "==" | "<=" | ">=" => python_version == want,
                    "!=" => python_version != want,
                    _ => false,
                });
            }
            // PEP 440 exclusion, forward form: the candidate here is
            // the environment value, which is not always a plain
            // release — `marker_python_version()` takes it verbatim
            // from config / the `python(abi)` version / the sitelib
            // path, with no plain-release validation. `<V` excludes
            // pre-releases of V itself and `>V` excludes
            // post-releases of V itself, so `python_version < '3.12'`
            // is false at env `3.12a1` and `python_version > '3.12'`
            // is false at env `3.12.post1`. `<=` / `>=` include them.
            // The bound must itself be a plain release: `packaging`
            // 26.3 carves out V's family only for a plain V —
            // `python_version > '3.12a1'` holds at env `3.12.post1`.
            if (op == "<" || op == ">")
                && let (Some(env_v), Some(want_v)) =
                    (pep440_parse(python_version), pep440_parse(want))
                && pep440_same_public(&env_v, &want_v)
                && want_v.pre().is_none()
                && want_v.post().is_none()
                && want_v.dev().is_none()
                && ((op == "<" && (env_v.pre().is_some() || env_v.dev().is_some()))
                    || (op == ">" && env_v.post().is_some()))
            {
                return Some(false);
            }
            // An unparsable candidate with a parseable operand is
            // a definite false: `Specifier.contains` is false for a
            // candidate that is not a version, so `!=` is false too
            // (the string fallback below would say true). The string
            // fallback stays for an operand that is also unparsable
            // (`!= '3.x'` holds at env `garbage` — the specifier is
            // invalid there, so `packaging` compares the strings).
            // Both checks are full parses: a two-`+` env is not a
            // version, and the operand check is strict
            // (`pep440_parse_strict`) — `'3.12_1'` is not a valid
            // specifier for `packaging` even though the port's lenient
            // parse accepts it, so the string fallback is correct
            // there too.
            if pep440_parse_with_local(python_version).is_none()
                && pep440_parse_strict(want).is_some()
            {
                return Some(false);
            }
            // The lenient comparison below must not run when the
            // environment value is not a version at all (a two-`+`
            // value): `packaging` rejects the candidate outright, so
            // the string fallback applies — the lenient parse would
            // compare the stripped env against a `_`-normalised
            // operand and return a version-based True where both
            // oracles say False (`< '3.12_1'` at env `3.12+foo+bar`).
            // The strictly-valid-operand case already returned
            // `Some(false)` above.
            let env_parses = pep440_parse_with_local(python_version).is_some();
            let cmp = match compare_versions(python_version, want) {
                Some(cmp) if !want.contains('+') && env_parses => cmp,
                _ => {
                    // `==` / `!=` with a local operand compare with
                    // the local segment kept (zero-padded):
                    // `== '3.12+foo'` holds at env `3.12.0+foo`.
                    // The ordering ops with a local operand keep the
                    // string fallback (an ordering specifier with a
                    // local version is invalid), and so does an
                    // `==` / `!=` whose local-aware comparison fails
                    // (an unparsable side).
                    if (op == "==" || op == "!=")
                        && want.contains('+')
                        && let Some(cmp) = compare_versions_with_local(python_version, want)
                    {
                        return Some(if op == "==" { cmp == 0 } else { cmp != 0 });
                    }
                    return Some(match op {
                        "==" | "<=" | ">=" => python_version == want,
                        "!=" => python_version != want,
                        _ => false,
                    });
                }
            };
            return Some(match op {
                "==" => cmp == 0,
                "!=" => cmp != 0,
                "<" => cmp < 0,
                "<=" => cmp <= 0,
                ">" => cmp > 0,
                ">=" => cmp >= 0,
                _ => true,
            });
        }
        // Reversed form, e.g. `"3.10" == python_version`: the
        // ordering operators flip (`"3.10" < python_version`
        // holds exactly when `python_version > "3.10"` does).
        // Without this the atom falls through to `true`, so a
        // requirement gated on a non-holding reversed comparison
        // is wrongly treated as holding.
        static PV_REV_RE: OnceLock<Regex> = OnceLock::new();
        let pv_rev_re = PV_REV_RE.get_or_init(|| {
            // Same matching-delimiter capture as PV_RE (see
            // QUOTED_STR): `"3.12'x" == python_version` must compare
            // `3.12'x`, not the truncated `3.12`.
            Regex::new(&format!(
                // The right-hand side may also be the quoted
                // name: `packaging` resolves a quoted string naming
                // an environment key as the key (`'3.12' ==
                // 'python_version'` holds on 3.12), so the reversed
                // form takes the quoted name as well as the bare
                // word (plusky CR 6403297782 comment 1). The quoted
                // name is captured and compared decoded, not matched
                // as raw source: `'python_versio\x6e'` names the key
                // too (plusky CR 6405197909 comment 2).
                r#"^{Q}\s*(===|~=|==|!=|<=|>=|<|>)\s*(?:(?<![A-Za-z0-9_.])python_version(?![A-Za-z0-9_.])|{Q})\s*$"#,
                Q = QUOTED_STR
            ))
            .expect("static regex")
        });
        if let Some(caps) = pv_rev_re.captures(atom).ok().flatten()
            && quoted_rhs_names_key(&caps, 4, "python_version")
        {
            let want = quoted_capture(&caps, 1)?;
            let want = want.as_ref();
            let op = caps.get(3).map(|m| m.as_str()).unwrap_or("");
            // The environment value is the specifier here, so when
            // it is not a version at all the specifier is invalid
            // and `packaging` falls back to its `_operators` table:
            // string equality for `==` / `<=` / `>=`, string
            // inequality for `!=`, a definite false for `<` / `>`.
            // `~=` has no entry there, so it stays invalid (`None`).
            // (`"garbage" == python_version` holds at env `garbage`.)
            // This runs before the unparsable-candidate guard below:
            // an invalid specifier falls back to the strings even
            // when the candidate is not a version either.
            if op != "===" && pep440_parse(python_version).is_none() {
                if op == "~=" {
                    return None;
                }
                return Some(match op {
                    "==" | "<=" | ">=" => want == python_version,
                    "!=" => want != python_version,
                    _ => false,
                });
            }
            // The environment value is the specifier here, so its
            // validity is decided FIRST: a local segment in it makes
            // the specifier invalid for `~=` and the ordering ops,
            // and for `==` / `!=` unless the env parses fully with
            // its local segment kept (a single `+`). When the
            // specifier is invalid, `packaging` never reaches
            // `contains()` — it falls back to the string operators
            // (`~=` has none, so it stays invalid). The candidate
            // guard below may fire only when the specifier IS valid:
            // with a local env and an unparsable candidate, `~=` in
            // an `or` branch must stay invalid, and a two-`+` env
            // falls back to string equality. `===` is raw string
            // equality and is unaffected.
            if python_version.contains('+') && op != "===" {
                if op == "~=" {
                    return None;
                }
                if op == "==" || op == "!=" {
                    if pep440_parse_with_local(python_version).is_none() {
                        // Two `+` segments (or another local shape
                        // that is not a version): the specifier is
                        // invalid, string fallback.
                        return Some(if op == "==" {
                            python_version == want
                        } else {
                            python_version != want
                        });
                    }
                    // Single-`+` env: the specifier is valid — fall
                    // through to the candidate guard, then the
                    // local-aware compare below.
                } else {
                    return Some(match op {
                        "<=" | ">=" => want == python_version,
                        _ => false,
                    });
                }
            }
            // `~=` needs a specifier with at least two release
            // segments: the specifier is built from the environment
            // value, and `~=3` is invalid in `packaging`, so the atom
            // is invalid (`None`) — the candidate guard below must
            // not turn it into a definite false. (A single-segment
            // env with a parseable candidate already returns `None`
            // from `reversed_compatible_release_holds`; this guard
            // covers the unparsable candidate, where the candidate
            // guard would otherwise fire first.)
            if op == "~=" {
                let ok = matches!(pep440_parse(python_version), Some(v) if v.release().len() >= 2);
                if !ok {
                    return None;
                }
            }
            // The quoted value is the candidate here: if it is not
            // a version at all, the atom is a definite false. In
            // `packaging` 26.3 `Specifier.contains` coerces an
            // unparsable candidate and returns False instead of
            // raising (versionchanged 26.0), so the definite false
            // matches the reference outcome - a single bad marker
            // still must not abort the whole check. (OCR NO-GO on
            // 8fc9da04: the previous comment claimed `contains`
            // raises InvalidVersion, which was wrong for 26.3.)
            // (`"garbage" == python_version` is false at env 3.12,
            // and so is `"garbage" != python_version`: the `!=`
            // specifier does not contain it either.) The candidate is
            // metadata, so validity is strict: a lenient parse would
            // accept `_` candidates (`"3_12" == python_version`
            // compared as 3.12) that `packaging` rejects (plusky CR
            // 6399014876 comment 2). Returning the definite false
            // rather than `None` matters: an invalid candidate must
            // not poison an `or` branch that holds
            // (`"garbage" == python_version or python_version ==
            // '3.12'` holds). `===` is raw string equality and is
            // unaffected, and `in` / `not in` never reach this branch.
            // This runs after the specifier-validity check above: with
            // a local env that makes the specifier invalid, that check
            // already returned (None for `~=`, string fallback else).
            if op != "===" && pep440_parse_strict(want).is_none() {
                return Some(false);
            }
            // `==` / `!=` with a local env that parses: compare with
            // the local segment kept (the specifier is valid here, and
            // the candidate parses — the guard above returned
            // otherwise). A candidate without the local segment never
            // matches `==`.
            if python_version.contains('+') && (op == "==" || op == "!=") {
                let cmp = compare_versions_with_local(python_version, want)?;
                return Some(if op == "==" { cmp == 0 } else { cmp != 0 });
            }
            // The specifier is built from the environment value here:
            // `"3.12" ~= python_version` asks whether the quoted
            // version satisfies `~= <env>`, and `===` is raw string
            // equality. A `.*` operand never parses as a version, so
            // a reversed prefix comparison fails closed (`packaging`
            // drops the requirement there).
            if op == "~=" {
                return Self::reversed_compatible_release_holds(python_version, want);
            }
            if op == "===" {
                return Some(want == python_version);
            }
            // PEP 440 exclusion: `<V` excludes pre-releases of V
            // itself and `>V` excludes post-releases of V itself —
            // `Specifier('<3.12').contains('3.12a1')` is false even
            // though `3.12a1 < 3.12`, and
            // `Specifier('>3.12').contains('3.12.post1')` is false.
            // `<=` / `>=` include them, and a pre/post-release of a
            // different version (`"3.11a1" < python_version`) is
            // unaffected. The forward form has the mirror guard: the
            // environment value is not always a plain release either.
            // The bound here is the environment value, so it must
            // itself be plain: `"3.12a1" < python_version` holds at
            // env `3.12.post1` (`packaging` 26.3 carves out V's
            // family only for a plain V).
            if (op == "<" || op == ">")
                && let (Some(want_v), Some(env_v)) =
                    (pep440_parse(want), pep440_parse(python_version))
                && pep440_same_public(&want_v, &env_v)
                && env_v.pre().is_none()
                && env_v.post().is_none()
                && env_v.dev().is_none()
                && ((op == "<" && (want_v.pre().is_some() || want_v.dev().is_some()))
                    || (op == ">" && want_v.post().is_some()))
            {
                return Some(false);
            }
            // A malformed marker version fails closed: the atom
            // does not hold.
            let cmp = compare_versions(python_version, want)?;
            return Some(match op {
                "==" => cmp == 0,
                "!=" => cmp != 0,
                "<" => cmp > 0,
                "<=" => cmp >= 0,
                ">" => cmp < 0,
                ">=" => cmp <= 0,
                _ => true,
            });
        }
        // `python_version in "..."` / `not in`: `packaging` does a string
        // containment check, e.g. `python_version in "2.6 2.7"` is false on
        // 3.13.
        static PV_IN_RE: OnceLock<Regex> = OnceLock::new();
        let pv_in_re = PV_IN_RE.get_or_init(|| {
            // No mandatory space after `in` / `not in` (plusky CR
            // 6399014876 comment 3): `python_version in'3.12'` is
            // valid and true on 3.12 — a quote may sit directly at
            // the operator boundary, as the string-marker patterns
            // already allow. The operand is captured through its
            // matching delimiter (see QUOTED_STR).
            Regex::new(&format!(
                r#"^python_version\s+(not\s+in|in)\s*{Q}\s*$"#,
                Q = QUOTED_STR
            ))
            .expect("static regex")
        });
        if let Some(caps) = pv_in_re.captures(atom).ok().flatten() {
            let op = caps.get(1).map(|m| m.as_str()).unwrap_or("");
            let want = quoted_capture(&caps, 2)?;
            let contains = want.contains(python_version);
            return Some(if op.starts_with("not") {
                !contains
            } else {
                contains
            });
        }
        // Reversed `in`, e.g. `"3.9" in python_version`: `packaging`
        // does a string containment check with the operands as written,
        // mirroring the forward form above. Without this the atom falls
        // through to the fail-closed backstop below, which would call a
        // holding containment false.
        static PV_IN_REV_RE: OnceLock<Regex> = OnceLock::new();
        let pv_in_rev_re = PV_IN_REV_RE.get_or_init(|| {
            // No mandatory space before `in` / `not in` either
            // (plusky CR 6399014876 comment 4): `'3.12'in
            // python_version` drops a valid dependency otherwise.
            // The operand is captured through its matching delimiter
            // (see QUOTED_STR): `"3.12'x" in python_version` must
            // test `3.12'x`, not the truncated `3.12`.
            Regex::new(&format!(
                // Quoted right-hand side, as in PV_REV_RE
                // above: `'3.1' in 'python_version'` is a string
                // containment check against the environment value,
                // and the quoted name is compared decoded.
                r#"^{Q}\s*(not\s+in|in)\s*(?:(?<![A-Za-z0-9_.])python_version(?![A-Za-z0-9_.])|{Q})\s*$"#,
                Q = QUOTED_STR
            ))
            .expect("static regex")
        });
        if let Some(caps) = pv_in_rev_re.captures(atom).ok().flatten()
            && quoted_rhs_names_key(&caps, 4, "python_version")
        {
            let want = quoted_capture(&caps, 1)?;
            let op = caps.get(3).map(|m| m.as_str()).unwrap_or("");
            let contains = python_version.contains(want.as_ref());
            return Some(if op.starts_with("not") {
                !contains
            } else {
                contains
            });
        }
        // `extra` is the requested extra, or `""` when none is
        // requested: `packaging` evaluates markers with `extra == ""`,
        // so only `extra == ""` holds in the default environment.
        if let Some(holds) = Self::string_marker_holds(atom, "extra", extra) {
            return Some(holds);
        }
        // sys_platform: we are always on Linux here, mirroring the
        // reference's environment. Evaluate properly instead of the old
        // win32-only heuristic, which wrongly treated
        // `sys_platform == "darwin"` as holding.
        if let Some(holds) = Self::string_marker_holds(atom, "sys_platform", "linux") {
            return Some(holds);
        }
        // The port only ever runs on Linux, mirroring the reference's
        // pinned environment.
        if let Some(holds) = Self::string_marker_holds(atom, "os_name", "posix") {
            return Some(holds);
        }
        if let Some(holds) = Self::string_marker_holds(atom, "platform_system", "Linux") {
            return Some(holds);
        }
        // platform_machine: pinned to x86_64, mirroring the reference's
        // build environment (the audit's python3-cffi FP came from failing
        // closed on `platform_machine != 'aarch64'`).
        if let Some(holds) = Self::string_marker_holds(atom, "platform_machine", "x86_64") {
            return Some(holds);
        }
        // platform_python_implementation: pinned to CPython, mirroring the
        // reference environment.
        if let Some(holds) =
            Self::string_marker_holds(atom, "platform_python_implementation", "CPython")
        {
            return Some(holds);
        }
        // implementation_name: pinned to `cpython`, the PEP 508 value of
        // `sys.implementation.name` for the CPython interpreter the
        // `platform_python_implementation` pin above already assumes.
        if let Some(holds) = Self::string_marker_holds(atom, "implementation_name", "cpython") {
            return Some(holds);
        }
        // Two recognized variables (`python_version ==
        // python_version`): a definite value per `packaging` (see
        // `variable_comparison_holds`), not invalid — this runs
        // before the guard below, which would return `None` for the
        // mentioned variable and poison the whole `or`. An invalid
        // var==var comparison is terminal too (`Some(None)`): it
        // must not fall through to the fail-closed loop below,
        // which keys on whichever unevaluated name it mentions
        // first instead of the semantic left-hand key
        // (`platform_version === platform_release` survived a true
        // `or` that way).
        if let Some(holds) = Self::variable_comparison_holds(atom, python_version, extra) {
            return holds;
        }
        // A comparison the evaluators above did not match: if it
        // mentions a variable the port evaluates, the form is not one
        // the port understands — an unquoted operand, an unknown
        // operator, a bare variable — so the atom is invalid, not
        // false. `packaging` rejects the whole marker there, and a
        // definite `false` would let `not` / `or` turn it into a
        // holding value (`not python_version == 3.12`,
        // `python_version >= '3.9' or python_version == 3.12`).
        for var in [
            "extra",
            "implementation_name",
            "os_name",
            "platform_machine",
            "platform_python_implementation",
            "platform_system",
            "python_version",
            "sys_platform",
        ] {
            if Self::mentions_var_outside_quotes(atom, var) {
                return None;
            }
        }
        // A lookalike variable (`xpython_version`, `myextra`) is not
        // the key it resembles: the var regexes above are anchored, so
        // they no longer evaluate it as that key — and it is invalid,
        // not holding, because `packaging` rejects the unknown key
        // outright. (The unrecognized-name check above already
        // rejects these names before this point, so this check is a
        // backstop for the class, not the live guard — it stays so a
        // lookalike can never be evaluated as the key it resembles
        // even if that check ever changes.)
        if Self::mentions_lookalike_var(atom) {
            return None;
        }
        // The remaining `default_environment()` keys are not evaluated:
        // fail closed rather than guess. The match is on the bare word
        // outside quotes, not a substring: a quoted value naming a key
        // (`foo == 'platform_release'`) is a value, not the variable
        // (the bare `foo` is unrecognized and rejected by the check
        // above, so this loop never sees it as a variable).
        for key in [
            "implementation_version",
            "platform_release",
            "platform_version",
            "python_full_version",
        ] {
            if Self::mentions_var_outside_quotes(atom, key) {
                // Validate the operator and operand before failing
                // closed: `~=` / `===` with an invalid operand are
                // UndefinedComparison in `packaging` regardless of
                // the unavailable value — the comparison is invalid,
                // not false (plusky CR 6403297782 comment 3). Only
                // the forward form validates the operand: there the
                // quoted string is the specifier operand. In the
                // reversed form (`'3.10' ~= python_full_version`) the
                // literal is the candidate and the specifier is built
                // from the (unknown) environment value, so there is
                // nothing to validate and the fail-closed `false`
                // stands. The operator itself is validated in either
                // direction: `platform_version` is a string key, so
                // `~=` / `===` on it are UndefinedComparison however
                // valid the operand looks, while the version keys
                // (`platform_release`, `python_full_version`,
                // `implementation_version`) accept them (plusky CR
                // 6404293800). A malformed escape in a quoted
                // operand is invalid the same way (plusky CR
                // 6405197909 comment 2): the shape gate already
                // accepted this atom as one comparison, so a failed
                // extraction is the malformed escape, not a form
                // the port cannot tell apart.
                let operands = Self::comparison_op_and_quoted_operands(atom)?;
                if !Self::version_operator_is_defined(key, operands.op) {
                    return None;
                }
                if let Some(rhs) = operands.rhs
                    && !Self::unevaluated_operand_is_valid(operands.op, &rhs)
                {
                    return None;
                }
                return Some(false);
            }
        }
        // A comparison with no bare-variable operand (`"a" == "b"`,
        // `"python_version" == "3.12"`) names no environment key at
        // all: `packaging` rejects it (UndefinedEnvironmentName), so
        // it is invalid, not holding.
        // A comparison with a quoted right-hand side naming an
        // unevaluated key (`'3.12.0' == 'python_full_version'`):
        // `packaging` resolves the quoted name as the environment
        // key (a Value on both sides takes the right-hand string
        // as the key — see `_evaluate_markers`), so this is a valid
        // comparison against an unknown value — fail closed, not
        // invalid. Any other quoted name is not a key, so the
        // fallthrough below still rejects it (plusky CR 6403297782
        // comment 1).
        if let Some(operands) = Self::comparison_op_and_quoted_operands(atom)
            && operands.lhs.is_some()
            && let Some(rhs) = operands.rhs
            && matches!(
                rhs.as_ref(),
                "implementation_version"
                    | "platform_release"
                    | "platform_version"
                    | "python_full_version"
            )
        {
            // The operator is validated here too: `'3.12' ===`
            // `'platform_version'` is UndefinedComparison, not a
            // fail-closed false (plusky CR 6404293800 comment 2).
            if !Self::version_operator_is_defined(rhs.as_ref(), operands.op) {
                return None;
            }
            return Some(false);
        }
        if !Self::atom_has_bare_variable_operand(atom) {
            return None;
        }
        // Unreachable in practice: every bare operand that reaches
        // here is a recognized key (the unrecognized-name check above
        // rejects the rest), and a recognized key is caught by the
        // evaluated-var guard or the fail-closed loop above. Invalid
        // rather than holding, so the fallthrough can never resurrect
        // an unknown variable if those guards ever change.
        None
    }

    /// Whether `version`'s release starts with `prefix`'s release
    /// (zero-padded, so `3.12` matches prefix `3.12.0`): the PEP 440
    /// prefix match behind `== '3.*'`. `None` when either side is not
    /// a PEP 440 version, or the prefix is not a plain release (a
    /// pre-release prefix such as `3.13a.*` is not a prefix
    /// specifier); an empty prefix (`== '.*'`) never parses either,
    /// so the caller falls back to the string operators rather than
    /// matching everything. A differing epoch is a definite false
    /// (the prefix cannot match), not `None`.
    fn version_prefix_holds(version: &str, prefix: &str) -> Option<bool> {
        // A local segment is not part of a prefix specifier:
        // `packaging` rejects `== '3.12+foo.*'` outright.
        if prefix.contains('+') {
            return None;
        }
        let current = pep440_parse(version)?;
        let want = pep440_parse(prefix)?;
        // The prefix match requires the same epoch: `== '1!3.*'`
        // holds at env `1!3.12` and fails at env `3.12`. A differing
        // epoch is a definite false, not invalidity (the string
        // fallback would give the same answer, but the definite value
        // must not poison an `or` branch).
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
    /// specifier for `packaging`: a strict PEP 440 version with at
    /// least two release segments and no local segment. Shared by
    /// [`Self::compatible_release_holds`] and the unevaluated-key
    /// validation below, which must reject an invalid `~=` operand
    /// before falling back to `Some(false)` (plusky CR 6403297782
    /// comment 3).
    fn compatible_release_operand_is_valid(operand: &str) -> bool {
        // A local segment is not part of a compatible-release
        // specifier: `packaging` rejects `~= '3.10+local'`.
        if operand.contains('+') {
            return false;
        }
        // The operand is metadata: strict validity, not the lenient
        // RPM parse — `~= '3_10'` is an invalid specifier for
        // `packaging` (UndefinedComparison), not `~= 3.10` (plusky CR
        // 6399014876 comment 2).
        let Some(want) = pep440_parse_strict(operand) else {
            return false;
        };
        // A compatible-release specifier needs at least two release
        // segments (`~= '3'` is invalid).
        want.release().len() >= 2
    }

    /// Whether `operand` is a valid arbitrary-equality (`===`)
    /// operand for `packaging`: the `Specifier` regex takes
    /// everything except whitespace, `;` (the marker separator)
    /// and `)` (the closing paren). Shared by the `python_version`
    /// `===` branch above and the unevaluated-key validation below
    /// (plusky CR 6403297782 comments 2 and 3).
    fn arbitrary_equality_operand_is_valid(operand: &str) -> bool {
        let trimmed = operand.trim();
        !trimmed
            .chars()
            .any(|c| c.is_whitespace() || c == ';' || c == ')')
    }

    /// Whether `op` is defined at all for the environment `key` in
    /// `packaging`: `~=` / `===` exist only on the version keys
    /// (`MARKERS_REQUIRING_VERSION` — `implementation_version`,
    /// `platform_release`, `python_full_version`, `python_version`),
    /// where they build a PEP 440 specifier; on every string key
    /// (`platform_version`, `sys_platform`, ...) they are
    /// UndefinedComparison in either direction, however
    /// version-looking the operand is (plusky CR 6404293800). Every
    /// other operator is defined for every key. Shared by the
    /// unevaluated-key loop, the quoted-key fallthrough and the
    /// var==var path below, so no direction can drop the operator
    /// and fail closed on an invalid comparison.
    fn version_operator_is_defined(key: &str, op: &str) -> bool {
        !matches!(op, "~=" | "===")
            || matches!(
                key,
                "implementation_version"
                    | "platform_release"
                    | "python_full_version"
                    | "python_version"
            )
    }

    /// Whether a comparison against an unevaluated (fail-closed) key
    /// with this operator and quoted operand is a valid comparison
    /// in `packaging` at all: `~=` needs a valid compatible-release
    /// specifier and `===` a valid arbitrary-equality operand; every
    /// other operator takes any quoted operand.
    fn unevaluated_operand_is_valid(op: &str, operand: &str) -> bool {
        match op {
            "~=" => Self::compatible_release_operand_is_valid(operand),
            "===" => Self::arbitrary_equality_operand_is_valid(operand),
            _ => true,
        }
    }

    /// The operator and quoted operands of a single comparison,
    /// with `None` for a bare-variable side and escapes decoded in
    /// the quoted values (see [`decode_marker_string`]). `None`
    /// when the atom is not a single comparison or a quoted
    /// operand's escape is malformed. Used by the unevaluated-key
    /// validation and the quoted-key fallthrough below.
    fn comparison_op_and_quoted_operands(atom: &str) -> Option<ComparisonOperands<'_>> {
        static CMP_RE: OnceLock<Regex> = OnceLock::new();
        let re = CMP_RE.get_or_init(|| {
            Regex::new(&format!(
                r#"^\s*(?:[A-Za-z_][A-Za-z0-9_.]*|{Q})\s*(===|~=|==|!=|<=|>=|<|>|\bin\b|not\s+in)\s*(?:[A-Za-z_][A-Za-z0-9_.]*|{Q})\s*$"#,
                Q = QUOTED_STR
            ))
            .expect("static regex")
        });
        let caps = re.captures(atom).ok().flatten()?;
        let op = caps.get(3).map(|m| m.as_str()).unwrap_or("");
        let lhs = match caps.get(1).or(caps.get(2)) {
            Some(m) => Some(decode_marker_string(m.as_str())?),
            None => None,
        };
        let rhs = match caps.get(4).or(caps.get(5)) {
            Some(m) => Some(decode_marker_string(m.as_str())?),
            None => None,
        };
        Some(ComparisonOperands { op, lhs, rhs })
    }

    /// Whether `version` satisfies the compatible-release specifier
    /// `~= operand`: `>= operand` and a prefix match on the operand
    /// with its last release segment dropped (`~= '3.10'` is `>= 3.10,
    /// == 3.*`, so `3.12` holds and `4.0` does not). `None` when the
    /// operand is not a valid specifier — a single-segment operand
    /// (`~= '3'`) is invalid in PEP 440, and a `.*` operand never
    /// parses as a version.
    fn compatible_release_holds(version: &str, operand: &str) -> Option<bool> {
        // An invalid operand stays invalid (`None`) even when the
        // candidate is unparsable — the candidate check must not
        // answer `Some(false)` for a specifier `packaging` rejects.
        // This runs before the candidate and epoch checks below.
        if !Self::compatible_release_operand_is_valid(operand) {
            return None;
        }
        let want = pep440_parse_strict(operand)?;
        // The candidate here is the environment value: if the operand
        // parses but the candidate does not, `Specifier.contains`
        // is a definite false (an unparsable candidate never
        // satisfies a specifier), not invalidity — `~=` must not
        // poison an `or` branch (`python_version ~= '3.10' or
        // sys_platform == 'linux'` holds at env `garbage`). The
        // operand is checked first: an invalid operand stays `None`
        // (`~=` has no `_operators` entry, so `packaging` raises
        // there and the whole marker is invalid). The candidate must
        // parse fully (local segment kept): a two-`+` value is not a
        // version, so `~=` is a definite false there too.
        let current = match pep440_parse_with_local(version) {
            Some(v) => v,
            None => return Some(false),
        };
        // The compatible release is `>= operand, == <prefix>.*`, and
        // the prefix match requires the same epoch: `~= '3.10'` does
        // not contain `1!3.12`.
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

    /// Whether the quoted `want` satisfies `~= <env>`: the reversed
    /// compatible release (`"3.12" ~= python_version` holds on 3.12,
    /// `"3.10" ~= python_version` does not — the specifier is built
    /// from the environment value). A local segment on the candidate
    /// is compared away (`"3.12+foo" ~= python_version` holds).
    /// `None` when `want` is not a version, or the environment value
    /// has fewer than two release segments.
    fn reversed_compatible_release_holds(env: &str, want: &str) -> Option<bool> {
        // No local check here: the specifier is built from the
        // environment value (`~= <env>`), and the quoted `want` is
        // the candidate — `packaging` holds `"3.12+foo" ~=
        // python_version` (Specifier('~=3.12').contains('3.12+foo')).
        // The `+` rejection belongs to the forward form only, where
        // the operand IS the specifier.
        let env_version = pep440_parse(env)?;
        let release = env_version.release();
        if release.len() < 2 {
            return None;
        }
        // The candidate is metadata: strict validity — `"3_10" ~=`
        // is not a version for `packaging`, not a lenient 3.10
        // (plusky CR 6399014876 comment 2). In `packaging` 26.3
        // `contains` coerces an unparsable candidate to False
        // rather than raising, so the candidate guard in the
        // caller already returns a definite false for it and this
        // strict parse never fails on an unparsable candidate.
        // (OCR NO-GO on 8fc9da04: the previous comment claimed
        // `contains` raises InvalidVersion.)
        let want_version = pep440_parse_strict(want)?;
        // Same epoch requirement as the forward form: `"1!3.12" ~=
        // python_version` does not hold on 3.12.
        if want_version.epoch() != env_version.epoch() {
            return Some(false);
        }
        if compare_versions(want, env)? < 0 {
            return Some(false);
        }
        let prefix = &release[..release.len() - 1];
        Some(
            (0..prefix.len())
                .all(|i| want_version.release().get(i).copied().unwrap_or(0) == prefix[i]),
        )
    }

    /// The text with quoted spans removed, so checks for variable
    /// names and `;` see only the comparison structure, never a quoted
    /// value that happens to mention one (`sys_platform != 'a;b'` has
    /// no `;` outside quotes; `sys_platform == "python_version"`
    /// mentions no variable).
    fn strip_quoted_spans(text: &str) -> String {
        let mut out = String::with_capacity(text.len());
        let mut in_quote: Option<char> = None;
        for c in text.chars() {
            match in_quote {
                Some(q) => {
                    if c == q {
                        in_quote = None;
                    }
                }
                None => match c {
                    '"' | '\'' => in_quote = Some(c),
                    _ => out.push(c),
                },
            }
        }
        out
    }

    /// Normalize `packaging`'s legacy variable spellings to their
    /// canonical names, as its parser does (`_parser.py`:
    /// `process_env_var` replaces `.` with `_`, and
    /// `python_implementation` maps to
    /// `platform_python_implementation`). Only bare tokens outside
    /// quoted spans are rewritten; quoted values are values, never
    /// variables. Without this, `sys.platform == 'win32'` falls
    /// through to the unknown-variable policy and holds (plusky CR
    /// 6400524969 follow-up); the same holds for the sibling aliases
    /// `os.name`, `platform.version`, `platform.machine`,
    /// `platform.python_implementation` and `python_implementation`.
    fn normalize_legacy_var_aliases(atom: &str) -> Cow<'_, str> {
        // Longest first, so `platform.python_implementation` wins
        // over the shorter `platform.*` prefixes.
        const ALIASES: [(&str, &str); 6] = [
            (
                "platform.python_implementation",
                "platform_python_implementation",
            ),
            ("platform.version", "platform_version"),
            ("platform.machine", "platform_machine"),
            ("sys.platform", "sys_platform"),
            ("os.name", "os_name"),
            ("python_implementation", "platform_python_implementation"),
        ];
        if !atom.contains('.') && !atom.contains("python_implementation") {
            return Cow::Borrowed(atom);
        }
        let mut out = String::with_capacity(atom.len());
        let mut rest = atom;
        let mut in_quote: Option<char> = None;
        while !rest.is_empty() {
            if let Some(q) = in_quote {
                // Copy through the closing quote (or the end, when
                // the quote never closes).
                match rest.find(q) {
                    Some(pos) => {
                        let end = pos + q.len_utf8();
                        out.push_str(&rest[..end]);
                        rest = &rest[end..];
                        in_quote = None;
                    }
                    None => {
                        out.push_str(rest);
                        break;
                    }
                }
                continue;
            }
            let c = rest.chars().next().unwrap();
            if c == '"' || c == '\'' {
                in_quote = Some(c);
                out.push(c);
                rest = &rest[c.len_utf8()..];
                continue;
            }
            let mut replaced = false;
            for (alias, canonical) in ALIASES {
                if rest.starts_with(alias) {
                    // Whole-word boundaries on both sides: a longer
                    // word (`xsys.platform`, `sys.platform2`) is a
                    // different token, not the alias.
                    let before_ok = out
                        .chars()
                        .last()
                        .is_none_or(|p| !(p.is_ascii_alphanumeric() || p == '_' || p == '.'));
                    let after = &rest[alias.len()..];
                    let after_ok = after
                        .chars()
                        .next()
                        .is_none_or(|n| !(n.is_ascii_alphanumeric() || n == '_' || n == '.'));
                    if before_ok && after_ok {
                        out.push_str(canonical);
                        rest = after;
                        replaced = true;
                        break;
                    }
                }
            }
            if !replaced {
                out.push(c);
                rest = &rest[c.len_utf8()..];
            }
        }
        Cow::Owned(out)
    }

    /// Evaluate `var1 op var2` where both operands are recognized
    /// variables, per `packaging` 26.3 `_evaluate_markers` /
    /// `_eval_op`: only the left-hand variable resolves to its
    /// environment value; the right-hand variable contributes its
    /// NAME as the literal. The outer `None` means the atom is not
    /// such a comparison — an unquoted literal
    /// (`python_version == 3.12`) or an unknown word
    /// (`python_version == foo`) stays for the guards below to
    /// reject. `Some(None)` is a var==var comparison that is
    /// itself invalid — `~=` (always) / `===` on a non-version key
    /// are UndefinedComparison there — and is terminal: the caller
    /// must not fall through to a fail-closed `false`. Without
    /// this the guard returned `None` for the
    /// right branch and poisoned the whole `or`
    /// (`python_version == '3.12' or python_version ==
    /// python_version` lost its warning; plusky CR 6400524969
    /// comment 4). A known but unevaluated left-hand variable
    /// (`python_full_version`, `platform_release`, ...) is false,
    /// not invalid, per the fail-closed policy for those keys — so a
    /// valid sibling in an `or` still counts (plusky CR 6401833728
    /// comment 1); `~=` stays invalid there as well, because the
    /// right-hand NAME is not a version specifier.
    fn variable_comparison_holds(
        atom: &str,
        python_version: &str,
        extra: &str,
    ) -> Option<Option<bool>> {
        // The variables the port evaluates, with their pinned
        // environment values (mirrors the dispatch above).
        let evaluated: [(&str, &str); 8] = [
            ("extra", extra),
            ("implementation_name", "cpython"),
            ("os_name", "posix"),
            ("platform_machine", "x86_64"),
            ("platform_python_implementation", "CPython"),
            ("platform_system", "Linux"),
            ("python_version", python_version),
            ("sys_platform", "linux"),
        ];
        // The remaining `default_environment()` keys the port knows
        // but fails closed on: they are recognized variable names
        // (so they take this path as the right-hand operand), but
        // their values are unknown, so they never take it as the
        // left-hand operand.
        const KNOWN_UNEVALUATED: [&str; 4] = [
            "implementation_version",
            "platform_release",
            "platform_version",
            "python_full_version",
        ];
        static VAR_CMP_RE: OnceLock<Regex> = OnceLock::new();
        let re = VAR_CMP_RE.get_or_init(|| {
            Regex::new(
                r#"^\s*([A-Za-z_][A-Za-z0-9_.]*)\s*(===|~=|==|!=|<=|>=|<|>|\bin\b|not\s+in)\s*([A-Za-z_][A-Za-z0-9_.]*)\s*$"#,
            )
            .expect("static regex")
        });
        let caps = re.captures(atom).ok().flatten()?;
        let var1 = caps.get(1).map(|m| m.as_str()).unwrap_or("");
        let op = caps.get(2).map(|m| m.as_str()).unwrap_or("");
        let var2 = caps.get(3).map(|m| m.as_str()).unwrap_or("");
        // Validate both variable names first: an unknown word on
        // either side is not a var==var comparison (the guard in
        // `marker_atom_holds_opt` decides it). A known but
        // unevaluated left-hand variable keeps its `None` marker for
        // the fail-closed branch below instead of bailing with `?`.
        let lhs_value = match evaluated.iter().find(|(v, _)| *v == var1) {
            Some((_, value)) => Some(*value),
            None if KNOWN_UNEVALUATED.contains(&var1) => None,
            None => return None,
        };
        if !evaluated.iter().any(|(v, _)| *v == var2) && !KNOWN_UNEVALUATED.contains(&var2) {
            return None;
        }
        // A known but unevaluated left-hand variable: the comparison
        // is false per the fail-closed policy for those keys (see the
        // unevaluated-keys loop in `marker_atom_holds_opt`), not
        // invalid — so a valid sibling in an `or` still counts
        // (plusky CR 6401833728 comment 1). `~=` is an exception:
        // `packaging` raises UndefinedComparison there because the
        // right-hand NAME is not a version specifier, so it stays
        // invalid. `===` on a string key (`platform_version ===
        // sys_platform`) is the other: the operator is undefined
        // for that key, while on a version key it is a valid
        // arbitrary-equality specifier and fails closed (plusky CR
        // 6404293800).
        let lhs_value = match lhs_value {
            Some(value) => value,
            None => {
                if op.trim() == "~=" || !Self::version_operator_is_defined(var1, op.trim()) {
                    return Some(None);
                }
                return Some(Some(false));
            }
        };
        // `packaging`'s `_operators` table: `<` / `>` are always
        // false, `<=` / `>=` are string equality; `==` / `!=` are
        // string equality / inequality; `in` / `not in` are string
        // containment with the operands as written. The left-hand
        // value is a version only for `python_version`, where the
        // `Specifier` path applies — but the right-hand side here is
        // a variable NAME, never a valid version, so the specifier
        // is always invalid and the same `_operators` fallback
        // applies, except `===`: arbitrary equality is a valid
        // specifier operator, so it compares the strings.
        let op_norm: String = op.split_whitespace().collect::<Vec<_>>().join(" ");
        // The fallthrough arm is an invalid var==var comparison
        // (`~=` always, `===` on a string key), terminal as
        // `Some(None)` — never a fallthrough to the caller.
        Some(match op_norm.as_str() {
            "==" => Some(lhs_value == var2),
            "!=" => Some(lhs_value != var2),
            "<" => Some(false),
            "<=" => Some(lhs_value == var2),
            ">" => Some(false),
            ">=" => Some(lhs_value == var2),
            "in" => Some(var2.contains(lhs_value)),
            "not in" => Some(!var2.contains(lhs_value)),
            "===" if var1 == "python_version" => Some(lhs_value == var2),
            _ => None,
        })
    }

    /// Whether `atom` mentions `var` as a bare word outside any quoted
    /// string. A quoted occurrence (`sys_platform == "python_version"`)
    /// does not count: the variable is a value there, not the
    /// comparison subject.
    fn mentions_var_outside_quotes(atom: &str, var: &str) -> bool {
        Self::strip_quoted_spans(atom)
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
            .any(|token| token == var)
    }

    /// Whether `atom` has a bare-word operand that contains a known
    /// marker key as a substring without being that key
    /// (`xpython_version`, `myextra`): a lookalike, not the key.
    /// Quoted values never count (see [`Self::strip_quoted_spans`]).
    fn mentions_lookalike_var(atom: &str) -> bool {
        Self::strip_quoted_spans(atom)
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
            .any(|token| {
                !token.is_empty()
                    && KNOWN_MARKER_VARS
                        .iter()
                        .any(|var| token != *var && token.contains(var))
            })
    }

    /// Whether every bare-variable operand in `atom` is a recognized
    /// PEP 508 environment key. An unrecognized bare name
    /// (`python_verison`, `sys_platfrom`, `foo`, `PYTHON_VERSION`)
    /// is not an environment key at all: `packaging` rejects the
    /// marker outright (UndefinedEnvironmentName), so the atom is
    /// invalid, not holding (plusky CR 6401833728 comment 2). The
    /// operator keywords `in` / `not` / `and` / `or` are not
    /// operands either — in an operand position they are a syntax
    /// error, glued or spaced (`python_full_version ==not`,
    /// `in==platform_version`) — while the quoted `'in'` is a value
    /// (plusky CR 6405197909 comment 1). Both operand captures are
    /// validated independently of the operator: a token filter
    /// cannot tell an operator `in` from an operand `in`. Runs
    /// after alias normalization, so `sys.platform` counts as
    /// `sys_platform`, and after the shape gate, so the atom is
    /// already exactly one comparison.
    fn bare_var_operands_are_recognized(atom: &str) -> bool {
        static OPERANDS_RE: OnceLock<Regex> = OnceLock::new();
        let re = OPERANDS_RE.get_or_init(|| {
            Regex::new(&format!(
                r#"^\s*(?:([A-Za-z_][A-Za-z0-9_.]*)|{Q})\s*(?:===|~=|==|!=|<=|>=|<|>|\bin\b|not\s+in)\s*(?:([A-Za-z_][A-Za-z0-9_.]*)|{Q})\s*$"#,
                Q = QUOTED_STR
            ))
            .expect("static regex")
        });
        let Some(caps) = re.captures(atom).ok().flatten() else {
            return false;
        };
        // Groups 1 and 4 are the bare operands; the quoted forms
        // (groups 2-3 and 5-6) are values, never variables.
        [caps.get(1), caps.get(4)]
            .into_iter()
            .flatten()
            .all(|operand| KNOWN_MARKER_VARS.contains(&operand.as_str()))
    }

    /// Whether `atom` — already validated as a single comparison by
    /// the shape gate — has a bare-variable operand, i.e. a word
    /// outside any quoted string other than the `in` / `not in`
    /// operator words. Quoted strings are values, not variables.
    fn atom_has_bare_variable_operand(atom: &str) -> bool {
        Self::strip_quoted_spans(atom)
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
            .any(|token| !matches!(token, "" | "in" | "not"))
    }

    /// Evaluate a `var == "value"` / `var != "value"` / `var in "value"` /
    /// `var not in "value"` comparison against a pinned value. Also handles
    /// the reversed `"value" == var` / `"value" != var` form (`==`/`!=` are
    /// symmetric) and the reversed `"value" in var` / `"value" not in var`
    /// form (containment with the operands as written). Returns `None`
    /// when the atom is not such a comparison.
    fn string_marker_holds(atom: &str, var: &str, pinned: &str) -> Option<bool> {
        // Per-`var` cached regexes: the pattern varies only with `var`,
        // which comes from a small fixed set of call sites.
        static STRING_MARKER_RES: [(&str, OnceLock<Regex>); 7] = [
            ("extra", OnceLock::new()),
            ("implementation_name", OnceLock::new()),
            ("os_name", OnceLock::new()),
            ("platform_machine", OnceLock::new()),
            ("platform_python_implementation", OnceLock::new()),
            ("platform_system", OnceLock::new()),
            ("sys_platform", OnceLock::new()),
        ];
        // Reversed-operand patterns for `"literal" == var` /
        // `"literal" != var` / `"literal" in var` /
        // `"literal" not in var`. `==`/`!=` are symmetric; `in` is
        // containment with the operands as written (`"win32" in
        // sys_platform` is false on Linux). A reversed `in` must be
        // matched here: the fail-closed backstop in
        // `marker_atom_holds_opt` only covers some of these keys, and
        // the rest would fall through to holding.
        static STRING_MARKER_REV_RES: [(&str, OnceLock<Regex>); 7] = [
            ("extra", OnceLock::new()),
            ("implementation_name", OnceLock::new()),
            ("os_name", OnceLock::new()),
            ("platform_machine", OnceLock::new()),
            ("platform_python_implementation", OnceLock::new()),
            ("platform_system", OnceLock::new()),
            ("sys_platform", OnceLock::new()),
        ];
        let cell = STRING_MARKER_RES
            .iter()
            .find(|(v, _)| *v == var)
            .map(|(_, cell)| cell);
        debug_assert!(
            cell.is_some(),
            "string_marker_holds called with unexpected var: {var}"
        );
        let cell = cell?;
        // Var on the left: `var == "value"`. The ordering operators
        // are valid here too, but `packaging` does NOT evaluate them
        // as string ordering (plusky CR 6399014876 comment 5; OCR
        // NO-GO on 01a6ed77): its `_operators` table maps `<` / `>`
        // to always-false and `<=` / `>=` to string equality, so
        // `sys_platform < 'win32'` is false on Linux while
        // `sys_platform <= 'linux'` is true. Without these arms the
        // atom fell through to invalid and poisoned the whole `or`
        // expression. Genuinely malformed atoms stay invalid: the
        // shape gate above already rejected anything that is not
        // exactly one comparison.
        let re = cell.get_or_init(|| {
            // The quoted operand is captured through its matching
            // delimiter (see QUOTED_STR) and the match must run to
            // the end of the atom: `["']([^"']*)["']` stops at the
            // other quote, so `sys_platform == "linux's"` captured
            // `linux` and compared that (plusky CR 6400524969
            // comment 3).
            Regex::new(&format!(
                r#"^{var}\s*(==|!=|<=|>=|<|>|\bin\b|not\s+in)\s*{Q}\s*$"#,
                Q = QUOTED_STR
            ))
            .expect("static regex")
        });
        if let Some(caps) = re.captures(atom).ok().flatten() {
            let op = caps.get(1).map(|m| m.as_str()).unwrap_or("");
            // A malformed escape returns `None` here, which the
            // caller treats as "not this comparison" — the atom
            // then reaches the evaluated-variable guard and is
            // invalid there, never a definite value (see
            // `decode_marker_string`).
            let want = quoted_capture(&caps, 2)?;
            let want = want.as_ref();
            // Normalize the operator (e.g. "not  in" -> "not in").
            let op_norm: String = op.split_whitespace().collect::<Vec<_>>().join(" ");
            match op_norm.as_str() {
                "==" => return Some(want == pinned),
                "!=" => return Some(want != pinned),
                // `_operators`: `<` / `>` are always false, `<=` /
                // `>=` are string equality — never ordering.
                "<" => return Some(false),
                "<=" => return Some(want == pinned),
                ">" => return Some(false),
                ">=" => return Some(want == pinned),
                "in" => return Some(want.contains(pinned)),
                "not in" => return Some(!want.contains(pinned)),
                _ => {}
            }
        }
        // Literal on the left: `"value" == var` / `"value" != var`.
        let rev_cell = STRING_MARKER_REV_RES
            .iter()
            .find(|(v, _)| *v == var)
            .map(|(_, cell)| cell)?;
        let rev_re = rev_cell.get_or_init(|| {
            // Same matching-delimiter capture as the forward form
            // (see QUOTED_STR).
            Regex::new(&format!(
                // Quoted right-hand side, as in PV_REV_RE
                // above: `'linux' == 'sys_platform'` resolves the
                // quoted name as the environment key (plusky CR
                // 6403297782 comment 1), compared decoded, not as
                // raw source. `===` / `~=` are not in the operator
                // set here, so those stay invalid for string keys,
                // matching `packaging`.
                r#"^{Q}\s*(==|!=|<=|>=|<|>|\bin\b|not\s+in)\s*(?:(?<![A-Za-z0-9_.]){var}(?![A-Za-z0-9_.])|{Q})\s*$"#,
                Q = QUOTED_STR
            ))
            .expect("static regex")
        });
        let caps = rev_re.captures(atom).ok().flatten()?;
        // A quoted right-hand side naming a different key is not
        // this comparison; the matching variable's evaluator (or
        // the quoted-key fallthrough) decides it.
        if !quoted_rhs_names_key(&caps, 4, var) {
            return None;
        }
        // Malformed escape: `None` fallthrough, invalid at the
        // caller's guards, as in the forward form above.
        let want = quoted_capture(&caps, 1)?;
        let want = want.as_ref();
        let op = caps.get(3).map(|m| m.as_str()).unwrap_or("");
        // Normalize the operator (e.g. "not  in" -> "not in").
        let op_norm: String = op.split_whitespace().collect::<Vec<_>>().join(" ");
        match op_norm.as_str() {
            "==" => Some(want == pinned),
            "!=" => Some(want != pinned),
            // `_operators`: `<` / `>` are always false, `<=` /
            // `>=` are string equality — never ordering.
            "<" => Some(false),
            "<=" => Some(want == pinned),
            ">" => Some(false),
            ">=" => Some(want == pinned),
            "in" => Some(pinned.contains(want)),
            "not in" => Some(!pinned.contains(want)),
            _ => None,
        }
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
        // A `;` outside quotes never occurs in a valid marker (see
        // `extra_names_in_marker`): the egg-info section synthesis
        // stores a `;`-joined remainder verbatim, and the reference
        // drops it as InvalidRequirement. Without this the evaluator's
        // first-matching-key-wins would cherry-pick one comparison out
        // of the joined string and ignore the rest. A `;` inside a
        // quoted value is just a value, not a separator.
        if Self::strip_quoted_spans(marker).contains(';') {
            return false;
        }
        Self::eval_marker_expr(marker, python_version, "")
    }

    /// Whether a marker holds when the named extra is requested: the
    /// same evaluation as [`Self::marker_holds_leftover`], with `extra`
    /// bound to `extra` instead of `""`. A compound marker still has to
    /// hold as a whole, so `python_version >= "3.15" and extra ==
    /// "client"` does not count on 3.13 even with the extra requested.
    fn marker_holds_leftover_with_extra(marker: &str, python_version: &str, extra: &str) -> bool {
        // Same `;` guard as `marker_holds_leftover`: the only caller
        // passes markers whose extra names came from
        // `extra_names_in_marker` (empty for `;` markers), so this is
        // defence in depth against a future caller passing one.
        if Self::strip_quoted_spans(marker).contains(';') {
            return false;
        }
        Self::eval_marker_expr(marker, python_version, extra)
    }

    /// The extra names a marker gates on: the right-hand sides of
    /// `extra == "<name>"` comparisons, either operand order, skipping
    /// the empty name (`extra == ""` already holds with no extra
    /// requested). Used by the leftover check to test whether a
    /// requirement declared under an extra counts as declared once that
    /// extra is requested.
    fn extra_names_in_marker(marker: &str) -> Vec<String> {
        // A `;` outside quotes never occurs in a valid marker: it
        // separates the requirement from its marker, and only the
        // egg-info section synthesis stores a `;`-joined remainder
        // verbatim (`sys_platform == "win32"; extra == "test"`). The
        // reference drops that string as InvalidRequirement, so the
        // extra half must not make the whole marker hold while the
        // other half is ignored — no names, no extra binding. A `;`
        // inside a quoted value (`extra == 'a;b'`) is just a value.
        if Self::strip_quoted_spans(marker).contains(';') {
            return Vec::new();
        }
        static EXTRA_EQ_RE: OnceLock<Regex> = OnceLock::new();
        let re = EXTRA_EQ_RE.get_or_init(|| {
            // Same matching-delimiter capture as the evaluator
            // (see QUOTED_STR): `extra == "a'b"` must yield `a'b`,
            // not the truncated `a`.
            Regex::new(&format!(r#"\bextra\s*==\s*{Q}"#, Q = QUOTED_STR)).expect("static regex")
        });
        static EXTRA_EQ_REV_RE: OnceLock<Regex> = OnceLock::new();
        let rev_re = EXTRA_EQ_REV_RE.get_or_init(|| {
            // The right-hand side may also be the quoted name
            // (`'test' == 'extra'` gates on `test` too), compared
            // decoded like every quoted capture.
            Regex::new(&format!(r#"{Q}\s*==\s*(?:\bextra\b|{Q})"#, Q = QUOTED_STR))
                .expect("static regex")
        });
        let mut names: Vec<String> = Vec::new();
        for caps in re.captures_iter(marker).filter_map(|c| c.ok()) {
            // The name is the decoded value (`extra == 'te\x73t'`
            // gates on `test`); a malformed escape makes the marker
            // invalid, so it names no extra at all.
            let Some(name) = quoted_capture(&caps, 1) else {
                continue;
            };
            if !name.is_empty() && !names.iter().any(|n| n == name.as_ref()) {
                names.push(name.into_owned());
            }
        }
        for caps in rev_re.captures_iter(marker).filter_map(|c| c.ok()) {
            // A quoted right-hand side must name `extra` itself
            // (decoded); any other quoted name is a different
            // comparison, not an extra gate.
            if !quoted_rhs_names_key(&caps, 3, "extra") {
                continue;
            }
            let Some(name) = quoted_capture(&caps, 1) else {
                continue;
            };
            if !name.is_empty() && !names.iter().any(|n| n == name.as_ref()) {
                names.push(name.into_owned());
            }
        }
        names
    }

    /// Strip one layer of parentheses, returning `None` unless the `(` at
    /// index 0 is matched by the final `)`. Depth-tracked: `(a) or (b)`
    /// starts with `(` and ends with `)` without the outer pair wrapping
    /// the whole expression, and must not be stripped. (The caller already
    /// rejected unbalanced input via [`Self::is_malformed_marker`].)
    fn strip_outer_parens(expr: &str) -> Option<&str> {
        let bytes = expr.as_bytes();
        if bytes.len() < 2 || bytes[0] != b'(' || bytes[bytes.len() - 1] != b')' {
            return None;
        }
        let mut depth = 0;
        let mut in_quote: Option<u8> = None;
        for (i, &b) in bytes.iter().enumerate() {
            if let Some(q) = in_quote {
                if b == q {
                    in_quote = None;
                }
                continue;
            }
            match b {
                b'"' | b'\'' => in_quote = Some(b),
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 && i != bytes.len() - 1 {
                        return None;
                    }
                }
                _ => {}
            }
        }
        Some(&expr[1..expr.len() - 1])
    }

    /// Evaluate a boolean marker expression with `and`/`or`/`not` over the
    /// single comparisons [`Self::marker_atom_holds_opt`] understands, failing
    /// closed on an invalid one (see [`Self::eval_marker_expr_opt`]).
    fn eval_marker_expr(expr: &str, python_version: &str, extra: &str) -> bool {
        Self::eval_marker_expr_opt(expr, python_version, extra).unwrap_or(false)
    }

    /// The tri-state form of [`Self::eval_marker_expr`]: `None` when any
    /// part of the expression is invalid, so `not` cannot negate an
    /// invalid atom into holding and the connectives cannot join one
    /// into a verdict — `packaging` rejects the whole marker there, and
    /// the requirement is dropped.
    fn eval_marker_expr_opt(expr: &str, python_version: &str, extra: &str) -> Option<bool> {
        let expr = expr.trim();
        // Fail-closed on malformed markers, matching `packaging`.
        if Self::is_malformed_marker(expr) {
            return None;
        }
        // Strip one layer of outer parentheses, but only when the `(` at
        // index 0 is matched by the final `)`. A bare first/last-character
        // check mangles `(a) or (b)` into `a) or (b)`.
        if let Some(inner) = Self::strip_outer_parens(expr) {
            return Self::eval_marker_expr_opt(inner, python_version, extra);
        }
        // `or` binds loosest.
        if let Some(idx) = find_top_level(expr, "or") {
            let left = Self::eval_marker_expr_opt(&expr[..idx], python_version, extra)?;
            let right = Self::eval_marker_expr_opt(&expr[idx + 2..], python_version, extra)?;
            return Some(left || right);
        }
        // Then `and`.
        if let Some(idx) = find_top_level(expr, "and") {
            let left = Self::eval_marker_expr_opt(&expr[..idx], python_version, extra)?;
            let right = Self::eval_marker_expr_opt(&expr[idx + 3..], python_version, extra)?;
            return Some(left && right);
        }
        // No unary `not` (plusky CR 6399014876 comment 6): PEP 508
        // has no unary `not` operator (only `not in`), and
        // `packaging` rejects the whole requirement as
        // InvalidRequirement there — so a leading `not` falls
        // through to the atom evaluator below, whose shape gate
        // rejects it as invalid instead of negating a comparison
        // `packaging` would never evaluate. The `not in` operator
        // is unaffected: it is matched inside the atom evaluators.
        // (The port used to extend PEP 508 with a unary `not`, in
        // both the spaced and the glued `not(` forms; that extension
        // is removed here.)
        // No bare `true` / `false` shortcut either: PEP 508 has no
        // boolean literals, and `packaging` rejects them as
        // InvalidMarker — so they fall through to the atom evaluator
        // below, whose shape gate rejects them as invalid instead of
        // letting one rescue a malformed marker (plusky CR 6403297782
        // comment 4).
        Self::marker_atom_holds_opt(expr, python_version, extra)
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

/// Compare dotted versions: -1, 0, 1; `None` when either side is
/// not a PEP 440 version. Delegates to pep440_rs (the same parser the
/// #1024 comparisons use); the hand-rolled segment splitter it
/// replaces silently dropped non-numeric segments, so a malformed
/// marker version compared as if its bad segments did not exist.
/// Callers fail closed on `None`, matching the malformed-marker
/// policy (`packaging` rejects the version outright).
fn compare_versions(a: &str, b: &str) -> Option<i32> {
    let (va, vb) = (pep440_parse(a)?, pep440_parse(b)?);
    Some(match va.cmp(&vb) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    })
}

/// Parse a PEP 440 version string keeping its local segment;
/// `None` when it is not one. `pep440_parse` drops the local
/// segment (`#1024`); this one does not, for comparisons where the
/// local segment matters — a `==` / `!=` specifier built from a
/// local environment value (`"3.12" == python_version` at env
/// `3.12+foo` is false, not a match on the stripped `3.12`).
fn pep440_parse_with_local(text: &str) -> Option<Pep440Version> {
    let text = text.trim();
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
    let text = text.trim();
    if text.is_empty() {
        return None;
    }
    text.parse().ok()
}

/// The PEP 508 `default_environment()` keys: the only bare-variable
/// names a marker may use. Anything else is not an environment key —
/// `packaging` rejects it outright (UndefinedEnvironmentName).
const KNOWN_MARKER_VARS: [&str; 12] = [
    "extra",
    "implementation_name",
    "implementation_version",
    "os_name",
    "platform_machine",
    "platform_python_implementation",
    "platform_release",
    "platform_system",
    "platform_version",
    "python_full_version",
    "python_version",
    "sys_platform",
];

/// A quoted string through its matching delimiter (`"..."` or
/// `'...'`). The regex engine has no backreferences in the patterns
/// below, so the two delimiter forms are separate alternatives;
/// [`quoted_capture`] reads whichever one matched. A naive
/// `["']([^"']*)["']` stops at the *other* quote, so
/// `== "3.12'x"` captures `3.12` and compares that (plusky CR
/// 6400524969 comments 2-3). Every quoted-operand pattern in this
/// file is built from this fragment.
const QUOTED_STR: &str = r#"(?:\"([^\"]*)\"|'([^']*)')"#;

/// The operator and decoded quoted operands of one marker
/// comparison (`None` operand = bare-variable side), as extracted
/// by `PythonCheck::comparison_op_and_quoted_operands`.
struct ComparisonOperands<'a> {
    op: &'a str,
    lhs: Option<Cow<'a, str>>,
    rhs: Option<Cow<'a, str>>,
}

/// The quoted value captured by [`QUOTED_STR`] starting at group
/// `first`: the double-quoted alternative's group, or the
/// single-quoted one, with its escapes decoded (see
/// [`decode_marker_string`]). `None` when an escape is malformed —
/// the atom is invalid, not a definite value.
fn quoted_capture<'t>(caps: &fancy_regex::Captures<'t, str>, first: usize) -> Option<Cow<'t, str>> {
    let raw = caps
        .get(first)
        .or_else(|| caps.get(first + 1))
        .map(|m| m.as_str())
        .unwrap_or("");
    decode_marker_string(raw)
}

/// Whether a reversed comparison's right-hand side names `key`:
/// the bare variable matched (no quoted capture at group `first`),
/// or the quoted name decodes to exactly `key`. `packaging`
/// resolves a quoted string naming an environment key as the key,
/// decoding escapes first, so `'sys_platfor\x6d'` names
/// `sys_platform` (plusky CR 6405197909 comment 2); a quoted name
/// for a different key, or a malformed escape, is not this
/// comparison.
fn quoted_rhs_names_key(caps: &fancy_regex::Captures<'_, str>, first: usize, key: &str) -> bool {
    if caps.get(first).is_none() && caps.get(first + 1).is_none() {
        return true;
    }
    matches!(quoted_capture(caps, first), Some(name) if name == key)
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

/// Whether `prefix` is a valid prefix specifier for `==` / `!=`
/// `.*`: parses strictly as a plain release — no pre/post/dev
/// segment, no local segment, non-empty, and no whitespace anywhere.
/// (`== '3.12a1.*'`, `== '3.12.post1.*'` and `== '3.12+foo.*'` are
/// invalid specifiers in `packaging`, so the string operators apply
/// there, not the prefix match.) The whitespace check is the whole
/// wildcard validation (plusky CR 6400524969 comment 1): `packaging`
/// strips only surrounding whitespace from a specifier, so `'3 .*'`
/// and `'3.12 .*'` are invalid specifiers that fall back to string
/// comparison — `pep440_parse_strict` trims, so without this check
/// the prefix validates after the trim and the prefix match runs on
/// a specifier `packaging` rejects.
fn pep440_prefix_is_valid(prefix: &str) -> bool {
    if prefix.contains('+') || prefix.chars().any(char::is_whitespace) {
        return false;
    }
    match pep440_parse_strict(prefix) {
        Some(v) => v.pre().is_none() && v.post().is_none() && v.dev().is_none(),
        None => false,
    }
}

/// Compare two PEP 440 versions keeping their local segments;
/// `None` when either side is not one. `compare_versions` strips
/// locals; this one does not.
fn compare_versions_with_local(a: &str, b: &str) -> Option<i32> {
    let (va, vb) = (pep440_parse_with_local(a)?, pep440_parse_with_local(b)?);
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
    let text = text.trim();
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
            let clause = clause.trim();
            let Some((op, ver)) = ["===", "==", ">=", "<=", "!=", "~=", ">", "<"]
                .iter()
                .find_map(|op| clause.strip_prefix(op).map(|v| (*op, v.trim())))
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
            let clause = clause.trim();
            let Some((op, ver)) = ["===", "==", ">=", "<=", "!=", "~=", ">", "<"]
                .iter()
                .find_map(|op| clause.strip_prefix(op).map(|v| (*op, v.trim())))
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
            let clause = clause.trim();
            let Some((op, ver)) = ["===", "==", ">=", "<=", "!=", "~=", ">", "<"]
                .iter()
                .find_map(|op| clause.strip_prefix(op).map(|v| (*op, v.trim())))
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
        assert!(PythonCheck::is_malformed_marker("(("));
        assert!(!PythonCheck::is_malformed_marker("(x)"));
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
        // string-fallback tension here. (An earlier version of
        // this comment claimed the raw oracle said true; that
        // was wrong - OCR NO-GO on 8fc9da04.)
        for (marker, holds) in [
            // Missed (comments 1, 3, 4, 5).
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
            // String ordering operators, forward and reversed
            // (comment 5): `packaging`'s `_operators` table maps
            // `<` / `>` to always-false and `<=` / `>=` to string
            // equality — never lexicographic ordering (OCR NO-GO on
            // 01a6ed77; the first version of this test pinned
            // ordering and was wrong). The `or` rows still hold or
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
            // specifier invalid (OCR NO-GO on 8fc9da04): the atom is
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
            // Forward `===` with internal whitespace is invalid
            // (OCR NO-GO on 8fc9da04), so the holding right side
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
    fn e3_find_top_level_skips_quoted_operators() {
        assert_eq!(find_top_level("'a or b' or c", "or"), Some(9));
        assert_eq!(find_top_level("a or b", "or"), Some(2));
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
        // python_version < "3.10" does not hold for 3.12.
        let content = "backcall\n[:python_version < \"3.10\"]\ntyping_extensions\n";
        let reqs = PythonCheck::parse_requirements(content, false, "3.12");
        assert_eq!(reqs.len(), 1);
        assert_eq!(reqs[0].name, "backcall");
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
    fn string_marker_regexes_are_keyed_by_var() {
        // The OnceLock table in `string_marker_holds` keys the cached
        // regex by `var`: an atom naming a different variable must not
        // match, even when another var's regex was compiled first.
        for var in ["extra", "os_name", "platform_system", "sys_platform"] {
            let pinned = match var {
                "extra" => "",
                "os_name" => "posix",
                "platform_system" => "Linux",
                "sys_platform" => "linux",
                _ => unreachable!(),
            };
            assert_eq!(
                PythonCheck::string_marker_holds(&format!("{var} == '{pinned}'"), var, pinned),
                Some(true),
                "own-var atom must match for {var}"
            );
            assert_eq!(
                PythonCheck::string_marker_holds("extra == ''", var, pinned),
                if var == "extra" { Some(true) } else { None },
                "other-var atom must not match for {var}"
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
