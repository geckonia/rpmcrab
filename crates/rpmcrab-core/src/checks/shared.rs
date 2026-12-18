//! Shared check helpers (`docs/DESIGN.md` §7.2).
//!
//! Path/mode predicates, tag readers, and regexes that two or more checks
//! would otherwise each write. A new check reuses these; new shared logic
//! goes here, not in the check.

use fancy_regex::Regex;

use crate::filter::Filter;
use crate::pkg::Pkg;
use crate::pkg::pkgfile::{PkgFile, is_reg};
use std::collections::HashMap;
use std::sync::OnceLock;

/// The run-scope key of a package: its `SOURCERPM` header value,
/// else the `Pkg.source_rpm` field (the same value when the header
/// was read through it), else the package name. Run-scoped checks
/// group the packages of one build by this key; a package without a
/// source groups under its own name, so it is only ever its own
/// sibling and per-package behaviour is preserved. This is the one
/// run-key helper: the build-membership checks and the candidate
/// groupings both read it, so a package answers to the same key
/// everywhere in the run.
///
/// The name-only fallback assumes two sourceless packages never
/// share a name in one run: same-name binaries would group and
/// credit each other. An arch-qualified fallback was considered
/// and rejected: the key also feeds the spelling source-name
/// credit, and any arch qualifier either breaks the keyless
/// name-parts credit or leaks arch tokens as credited words.
/// Real runs never hit the collision — every binary they hold
/// carries a `SOURCERPM`.
pub(crate) fn binary_source_key(pkg: &Pkg) -> String {
    if let Some(srpm) = pkg.tag_str(librpm::Tag::SOURCERPM)
        && !srpm.is_empty()
    {
        return srpm;
    }
    if let Some(srpm) = &pkg.source_rpm
        && !srpm.is_empty()
    {
        return srpm.clone();
    }
    pkg.name.clone()
}

/// The `SOURCERPM` spellings a source package answers to: its header
/// name-version-release plus the `.src.rpm` / `.nosrc.rpm` suffix. A
/// run-scoped check judges a build only when the run holds a source
/// package whose spelling equals the build's key — file names are
/// not consulted, only header identity.
pub(crate) fn source_package_keys(pkg: &Pkg) -> Vec<String> {
    let version = pkg.tag_str(librpm::Tag::VERSION).unwrap_or_default();
    let release = pkg.tag_str(librpm::Tag::RELEASE).unwrap_or_default();
    [".src.rpm", ".nosrc.rpm"]
        .iter()
        .map(|ext| format!("{}-{}-{}{}", pkg.name, version, release, ext))
        .collect()
}

/// The source package name a `SOURCERPM` value names: the value is
/// `<name>-<version>-<release>.src.rpm`, and only the name is stable
/// across the subpackages of one build. A value in any other shape is
/// returned whole, so it never equals a real package name by accident.
pub(crate) fn source_pkg_name(sourcerpm: &str) -> &str {
    let stem = sourcerpm.strip_suffix(".src.rpm").unwrap_or(sourcerpm);
    match stem.rsplit_once('-') {
        Some((rest, _release)) => match rest.rsplit_once('-') {
            Some((name, _version)) if !name.is_empty() => name,
            _ => stem,
        },
        None => stem,
    }
}

/// Whether a package file entry is a `%ghost`: the header flag on
/// the entry and the package's ghost list are two spellings of the
/// same fact, and either marks the entry as not shipped content.
pub(crate) fn is_ghost_file(pkg: &Pkg, file: &PkgFile) -> bool {
    file.is_ghost() || pkg.ghost_files.contains(&file.name)
}

/// Lexically normalise an absolute path: `.` components drop out,
/// `..` resolves against the components before it (and above the
/// root is dropped), duplicate slashes collapse. Pure string
/// manipulation — no filesystem access.
pub(crate) fn normalise_absolute_path(path: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    for comp in path.split('/') {
        match comp {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            c => parts.push(c),
        }
    }
    format!("/{}", parts.join("/"))
}

/// `AbstractCheck.macro_regex`: `%+[{(]?[a-zA-Z_]\w{2,}[)}]?`.
static MACRO_REGEX: OnceLock<Regex> = OnceLock::new();
pub fn macro_regex() -> &'static Regex {
    MACRO_REGEX.get_or_init(|| Regex::new(r"%+[{(]?[a-zA-Z_]\w{2,}[)}]?").expect("static regex"))
}

/// The devel keyword set shared by the three devel-name regexes
/// (`devel_regex`, `devel_infix_regex`, `devel_underscore_regex`):
/// the keyword is one concept; the position (suffix, infix,
/// underscore) is what differs per regex.
const DEVEL_KEYWORDS: &str = "debug(info|source)?|devel|headers|source|static|prof";

/// `FilesCheck.devel_regex`: `(.*)-(debug(info|source)?|devel|headers|source|static|prof)$`.
static DEVEL_REGEX: OnceLock<Regex> = OnceLock::new();
pub fn devel_regex() -> &'static Regex {
    DEVEL_REGEX
        .get_or_init(|| Regex::new(&format!(r"(.*)-({DEVEL_KEYWORDS})$")).expect("static regex"))
}

/// Devel keyword as a hyphen-delimited component (`-devel-32bit`,
/// `-devel-doc`, `-debug-libs`, ...) rather than a name suffix.
/// Biarch/flavored devel packages are devel packages, so their own
/// requirements must not trip `devel-dependency` or
/// `explicit-lib-dependency`; the reference only matches the suffix form.
static DEVEL_INFIX_REGEX: OnceLock<Regex> = OnceLock::new();
pub fn devel_infix_regex() -> &'static Regex {
    DEVEL_INFIX_REGEX
        .get_or_init(|| Regex::new(&format!(r"(.*)-({DEVEL_KEYWORDS})-")).expect("static regex"))
}

/// Devel keyword as an underscore-flavoured component
/// (`patterns-kde-devel_qt5`): the patterns naming scheme appends the
/// flavour to the devel component with an underscore instead of a
/// hyphen. TagsCheck credits this form for `patterns-*` requirers.
static DEVEL_UNDERSCORE_REGEX: OnceLock<Regex> = OnceLock::new();
pub fn devel_underscore_regex() -> &'static Regex {
    DEVEL_UNDERSCORE_REGEX
        .get_or_init(|| Regex::new(&format!(r"(.*)-({DEVEL_KEYWORDS})_")).expect("static regex"))
}

/// The library-name first alternative shared by the two lib
/// regexes: a `lib*` name (with an optional `compat-` prefix),
/// optionally followed by a `.so` leaf. The second alternative is
/// what differs (see `explicit_lib_package_regex`).
const LIB_NAME_PREFIX: &str = r"^(?:compat-)?lib.*?(\.so.*)?";

/// `lib_package_regex`: `(?:^(?:compat-)?lib.*?(\.so.*)?|libs?[\d-]*)$`, case-insensitive.
static LIB_PACKAGE_REGEX: OnceLock<Regex> = OnceLock::new();
pub fn lib_package_regex() -> &'static Regex {
    LIB_PACKAGE_REGEX.get_or_init(|| {
        Regex::new(&format!(r"(?i)(?:{LIB_NAME_PREFIX}|libs?[\d-]*)$")).expect("static regex")
    })
}

/// `explicit_lib_package_regex`: start-anchored variant of
/// `lib_package_regex`, for `explicit-lib-dependency` only. The
/// reference's unanchored `libs?[\d-]*` alternative matches any
/// dependency name *ending* in "lib" (e.g. `appstream-glib`), which is
/// not a library at all. Per openSUSE naming policy library packages
/// are named `lib*`; anchoring to that prefix keeps genuine `libfoo`
/// findings while silencing the suffix false positives. This knowingly
/// silences non-`lib*` true positives like `Requires: zlib`, where the
/// reference is right.
static EXPLICIT_LIB_PACKAGE_REGEX: OnceLock<Regex> = OnceLock::new();
pub fn explicit_lib_package_regex() -> &'static Regex {
    EXPLICIT_LIB_PACKAGE_REGEX.get_or_init(|| {
        Regex::new(&format!(r"(?i)(?:{LIB_NAME_PREFIX}|^libs?[\d-]*)$")).expect("static regex")
    })
}

/// ELF identification magic: `0x7f` followed by `ELF`. One home for the
/// constant: the byte check (`is_elf_bytes`) and the magic-string check
/// (`is_elf_file`) both read it, so the two spellings cannot drift.
pub(crate) const ELF_MAGIC: &[u8; 4] = b"\x7fELF";

/// Whether raw bytes start with the ELF identification magic.
pub(crate) fn is_elf_bytes(data: &[u8]) -> bool {
    data.starts_with(ELF_MAGIC)
}

/// Whether libmagic describes a file as an ELF object: its description
/// starts with `ELF `, as in "ELF 64-bit LSB executable, x86-64". The
/// `files.rs` gate used the bare `"ELF"` prefix and the library checks
/// `"ELF "`; both spellings agree on every real `file` output, so the
/// spaced form is canonical and the unspaced one is gone.
pub(crate) fn is_elf_file(magic: &str) -> bool {
    magic.starts_with("ELF ")
}

/// Whether libmagic describes a file as a POSIX shell script.
pub(crate) fn is_posix_shell_script(magic: &str) -> bool {
    magic.starts_with("POSIX shell script")
}

/// Whether libmagic describes a file as a bash script.
pub(crate) fn is_bash_script(magic: &str) -> bool {
    magic.starts_with("Bourne-Again shell script")
}

/// Whether libmagic describes a file as text: `text` as a whole word of
/// the description, as in "ASCII text" or "UTF-8 Unicode text". A
/// substring test would also open the gate for binary formats whose
/// descriptions merely contain the letters -- the "texture" of
/// "Khronos KTX texture", a "context" record -- and their compressed
/// payloads then false-fire on coincidental control bytes (issue #533).
pub(crate) fn is_text_file(magic: &str) -> bool {
    magic
        .split(|c: char| !c.is_alphanumeric())
        .any(|word| word.eq_ignore_ascii_case("text"))
}

/// The reference's `pkg[tag] or pkg.scriptprog(prog)`: the scriptlet body
/// wins whenever it is non-empty; an empty body falls back to the `-p`
/// interpreter string. This is the one place that choice is made -- every
/// check that needs a scriptlet goes through this helper instead of
/// open-coding the choice (see the `scriptlet_choice` test).
pub(crate) fn script_body_or_prog(pkg: &Pkg, tag: librpm::Tag, prog: librpm::Tag) -> String {
    let body = pkg.tag_str(tag).unwrap_or_default();
    if body.is_empty() {
        pkg.scriptprog(prog)
    } else {
        body
    }
}

/// The package's SOURCE_DATE_EPOCH as epoch seconds, when one is
/// known per package. A package whose BUILDHOST is `reproducible`
/// was built by the configuration that sets
/// `%use_source_date_epoch_as_buildtime`, so its BUILDTIME is the
/// SOURCE_DATE_EPOCH; a missing BUILDTIME there leaves no known
/// value, because the `SOURCE_DATE_EPOCH` environment variable
/// applies to every package in the run, not to this package.
/// Otherwise the environment variable, when set to an integer, is
/// the only known value; with neither, there is nothing to compare
/// embedded timestamps against.
pub(crate) fn source_date_epoch_seconds(pkg: &Pkg) -> Option<i64> {
    resolve_source_date_epoch(
        pkg.tag_str(librpm::Tag::BUILDHOST).as_deref(),
        pkg.tag_i64(librpm::Tag::BUILDTIME),
        env_source_date_epoch(),
    )
}

/// The package's `SOURCE_DATE_EPOCH`, when one is in effect.
///
/// Sourcing order (issue #1180): the package header wins. Under the
/// Factory build configuration (`%use_source_date_epoch_as_buildtime Y`
/// together with `%_buildhost reproducible`) BUILDTIME is the SDE of
/// the package, and the header value is per-package where the
/// environment variable applies to every package in a run. A
/// `reproducible` BUILDHOST with no BUILDTIME leaves no known value:
/// the reproducible configuration guarantees a BUILDTIME, so its
/// absence means the header carries no per-package SDE and the
/// environment value cannot stand in for it. Otherwise the
/// environment value, when set to an integer, is the only known
/// value; with neither there is no SDE in effect and callers keep
/// their default behaviour.
pub fn source_date_epoch(pkg: &Pkg) -> Option<time::OffsetDateTime> {
    source_date_epoch_from_parts(
        pkg.tag_str(librpm::Tag::BUILDHOST).as_deref(),
        pkg.tag_i64(librpm::Tag::BUILDTIME),
        env_source_date_epoch(),
    )
}

/// The pure form of [`source_date_epoch`], so tests can pin the
/// matrix without crafting a package header.
fn source_date_epoch_from_parts(
    buildhost: Option<&str>,
    buildtime: Option<i64>,
    env_sde: Option<i64>,
) -> Option<time::OffsetDateTime> {
    resolve_source_date_epoch(buildhost, buildtime, env_sde)
        .and_then(|e| time::OffsetDateTime::from_unix_timestamp(e).ok())
}

/// The sourcing rule both SDE consumers share: BUILDTIME counts as
/// the SDE only when BUILDHOST is exactly `reproducible`; in every
/// other case the environment value (already parsed, `None` when
/// unset or unparsable) rules. A `reproducible` BUILDHOST with no
/// BUILDTIME leaves no known value: the reproducible configuration
/// guarantees a BUILDTIME, so its absence means the header carries
/// no per-package SDE.
fn resolve_source_date_epoch(
    buildhost: Option<&str>,
    buildtime: Option<i64>,
    env_sde: Option<i64>,
) -> Option<i64> {
    match (buildhost, buildtime) {
        (Some("reproducible"), Some(buildtime)) if buildtime >= 0 => Some(buildtime),
        // A negative BUILDTIME is no value: it would make every
        // embedded timestamp read as after the epoch. A missing
        // BUILDTIME is no value either: the reproducible
        // configuration guarantees one.
        (Some("reproducible"), _) => None,
        _ => env_sde,
    }
}

/// `$SOURCE_DATE_EPOCH` from the environment, parsed once per
/// process. A value that is not a valid epoch is ignored, as if
/// unset.
fn env_source_date_epoch() -> Option<i64> {
    static ENV_SDE: OnceLock<Option<i64>> = OnceLock::new();
    *ENV_SDE.get_or_init(|| {
        parse_env_source_date_epoch(std::env::var("SOURCE_DATE_EPOCH").ok().as_deref())
    })
}

/// The pure parse behind [`env_source_date_epoch`]: the
/// reproducible-builds value is a non-negative decimal integer,
/// digits only -- no sign and no surrounding whitespace. Anything
/// else is no value; a negative epoch in particular would turn the
/// embedded-timestamp comparisons into mass positives.
fn parse_env_source_date_epoch(raw: Option<&str>) -> Option<i64> {
    raw.and_then(parse_source_date_epoch_value)
}

/// A `SOURCE_DATE_EPOCH` value per the reproducible-builds spec: a
/// non-negative decimal integer, digits only -- no sign and no
/// surrounding whitespace. Anything else is no value.
fn parse_source_date_epoch_value(v: &str) -> Option<i64> {
    if v.is_empty() || !v.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    v.parse::<i64>().ok()
}

/// One scriptlet of a package: its `%`-label, its interpreter (the `-p`
/// program string, empty when the header carries none) and one body.
/// Checks that scan scriptlets take their slots from here instead of each
/// walking `SCRIPT_TAGS`; which slots a check reads, and which
/// interpreters it acts on, stays the check's own business.
pub(crate) struct ScriptletSlot {
    pub label: &'static str,
    pub prog: String,
    pub body: String,
}

/// The package's scriptlets for the given `SCRIPT_TAGS` labels, in table
/// order. A slot with several bodies (the trigger slots) yields one entry
/// per body; the `*PROG` tag is a parallel array there, so body `i` pairs
/// with prog `i`. A slot whose prog array has no entry for a body falls
/// back to the joined `scriptprog` string (the single-body slots store
/// their interpreter that way).
pub(crate) fn scriptlets_for(pkg: &Pkg, labels: &[&str]) -> Vec<ScriptletSlot> {
    let mut slots = Vec::new();
    for (body_tag, prog_tag, label) in crate::pkg::SCRIPT_TAGS {
        if !labels.contains(label) {
            continue;
        }
        let progs = pkg.tag_str_array(*prog_tag);
        for (idx, body) in pkg.tag_str_array(*body_tag).into_iter().enumerate() {
            let prog = progs
                .get(idx)
                .cloned()
                .unwrap_or_else(|| pkg.scriptprog(*prog_tag));
            slots.push(ScriptletSlot { label, prog, body });
        }
    }
    slots
}

/// File names that are never executed as shipped: generator inputs and
/// overlay/skeleton templates. The shipped file is rendered first, so a
/// `dash -n` failure in it is unrendered template text, not a failure in
/// any executed script.
pub(crate) fn is_template_script(name: &str) -> bool {
    name.ends_with(".skel") || name.ends_with(".ww") || name.ends_with(".in")
}

/// Whether the content is a polyglot program whose shell prologue hands
/// execution to another interpreter, rather than a shell script. The scan
/// covers the first fifteen code lines (blank lines and comments skipped): a
/// switch idiom there means the rest of the file is the other language's
/// code, and a `dash -n` failure in it is not a shell syntax error.
/// Limitation: the skip covers the whole file, so a genuine bashism
/// on a pre-switch prologue line is silenced too, and both findings
/// are suppressed (`bin-sh-syntax-error` and `potential-bashisms`).
pub(crate) fn is_polyglot_wrapper(content: &str) -> bool {
    let mut self_vars: Vec<String> = Vec::new();
    let mut code_lines = 0;
    for line in content.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        code_lines += 1;
        if code_lines > 15 {
            break;
        }
        if let Some(var) = self_var_assignment(trimmed) {
            self_vars.push(var);
        }
        if is_switch_line(trimmed, &self_vars) {
            return true;
        }
    }
    false
}

/// A `var=$0` assignment in the prologue, for the indirection form
/// (`argv0=$0`, then `exec wish "$argv0"`). An `export`/`local`
/// prefix is accepted (`export argv0=$0`); a longer variable name that
/// merely starts with those letters (`exportfoo=$0`) is not a prefix.
fn self_var_assignment(line: &str) -> Option<String> {
    // Strip a leading `export`/`local` keyword (keyword + whitespace
    // only, so `exportfoo=$0` keeps its full variable name).
    let mut rest = line;
    for kw in ["export", "local"] {
        if let Some(after) = rest.strip_prefix(kw)
            && after.starts_with(char::is_whitespace)
        {
            rest = after.trim_start();
            break;
        }
    }
    let (var, mut value) = rest.split_once('=')?;
    if var.is_empty()
        || !var.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        || var.chars().next().is_some_and(|c| c.is_ascii_digit())
    {
        return None;
    }
    value = value.trim();
    value = value.strip_suffix('\\').unwrap_or(value).trim();
    value = value.strip_suffix(';').unwrap_or(value).trim();
    value = value.strip_prefix(['"', '\'']).unwrap_or(value);
    value = value.strip_suffix(['"', '\'']).unwrap_or(value);
    // `${0}` is the same self reference as `$0` (the indirection
    // check in `exec_switch` already treats both as self targets).
    if value == "$0" || value == "${0}" {
        Some(var.to_string())
    } else {
        None
    }
}

fn exec_switch_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r#"(?:^'''|^|[;&|]\s*|then\s+|else\s+|eval\s+'?)exec['"]?\s+(['"]?)([^\s'"]+)"#)
            .expect("static regex")
    })
}

/// An `exec` command whose target is another interpreter and whose
/// arguments re-run the script itself: `exec wish "$0"`, `eval 'exec perl
/// -x $0'`, `//bin/true && exec stap -g $0`, `exec 'wish' "$argv0"` after
/// `argv0=$0`. A re-exec under a shell (`sh`, `dash`, `bash`, `ksh`,
/// `zsh`) or of the script itself is not a switch.
fn exec_switch(line: &str, self_vars: &[String]) -> bool {
    let Some(caps) = exec_switch_re().captures(line).ok().flatten() else {
        return false;
    };
    let Some(target) = caps.get(2).map(|m| m.as_str()) else {
        return false;
    };
    if target == "$0" || target == "${0}" {
        return false;
    }
    if target
        .rsplit('/')
        .next()
        .is_some_and(|base| matches!(base, "sh" | "dash" | "bash" | "ksh" | "zsh"))
    {
        return false;
    }
    let Some(m) = caps.get(0) else {
        return false;
    };
    let rest = &line[m.end()..];
    rest.contains("$0")
        || rest.contains("${0}")
        || self_vars
            .iter()
            .any(|v| rest.contains(&format!("${v}")) || rest.contains(&format!("${{{v}}}")))
}

fn bare_interp_switch_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^(wish\w*|tclsh|perl|python[\d.]*|ruby|guile[\d.-]*|stap)\b.*\$0")
            .expect("static regex")
    })
}

/// A bare invocation of a known interpreter on the script itself, with no
/// `exec` in sight: `wishwn "$0" "$@" &`.
fn bare_interp_switch(line: &str) -> bool {
    bare_interp_switch_re().is_match(line).unwrap_or(false)
}

/// A variable-held interpreter extracting the script itself: `$ruby -x
/// $0` (the `-x` flag tells the interpreter to skip ahead to its own code
/// in this file).
fn variable_x_switch(line: &str) -> bool {
    let tokens: Vec<&str> = line.split_whitespace().collect();
    let Some(first) = tokens.first() else {
        return false;
    };
    if !first.starts_with('$') {
        return false;
    }
    let Some(x) = tokens.iter().position(|t| *t == "-x") else {
        return false;
    };
    tokens[x + 1..].iter().any(|t| t.contains("$0"))
}

/// Whether one prologue code line hands execution to another interpreter
/// with the script itself as input.
fn is_switch_line(line: &str, self_vars: &[String]) -> bool {
    exec_switch(line, self_vars) || bare_interp_switch(line) || variable_x_switch(line)
}

/// Shared dispatch for the shell-script checks (`BashismsCheck`,
/// `ShellSyntaxCheck`): the prologue both used to spell out -- drop
/// ghost files, count the file, skip non-regular files, gate on the
/// libmagic description, skip generator templates, cache by md5 with
/// the polyglot-wrapper short-circuit -- with only the magic
/// predicate, the scan, and the emission differing per check. The
/// template/polyglot predicates live in this module, next to the
/// helper; the helper reuses them rather than re-spelling the prologue
/// a third time. Returns the number of
/// non-ghost files seen, so the caller can credit its
/// `checked_files` count (the reference counts every non-ghost file,
/// even ones the later gates skip).
/// Whether `pkgfile` would be handed to a script tool by
/// [`dispatch_script_files`]: a non-ghost regular file whose magic
/// the predicate accepts and whose name is not a generator template.
/// The script checks use this to record that a tool was needed even
/// when the tool is absent and dispatch never runs.
pub(crate) fn script_dispatch_eligible(
    pkg: &Pkg,
    pkgfile: &PkgFile,
    is_script: impl Fn(&str) -> bool,
) -> bool {
    !pkg.ghost_files.contains(&pkgfile.name)
        && is_reg(pkgfile.mode)
        && is_script(&pkgfile.magic)
        && !is_template_script(&pkgfile.name)
}

/// Whether the package holds at least one script the dispatch would
/// hand to the tool.
pub(crate) fn has_dispatchable_script(pkg: &Pkg, is_script: impl Fn(&str) -> bool) -> bool {
    pkg.files
        .iter()
        .any(|pkgfile| script_dispatch_eligible(pkg, pkgfile, &is_script))
}

pub(crate) fn dispatch_script_files<T>(
    pkg: &Pkg,
    is_script: impl Fn(&str) -> bool,
    cache: &mut HashMap<String, T>,
    mut scan: impl FnMut(&str) -> T,
    mut emit: impl FnMut(&Pkg, &PkgFile, &T, &mut Filter),
    out: &mut Filter,
) -> usize
where
    T: Default,
{
    let mut counted = 0;
    for pkgfile in &pkg.files {
        // The reference counts every non-ghost file (files_re is `.*`)
        // and drops ghosts from the dispatch list, so a ghost script is
        // never handed to the tools.
        if pkg.ghost_files.contains(&pkgfile.name) {
            continue;
        }
        counted += 1;
        if !script_dispatch_eligible(pkg, pkgfile, &is_script) {
            continue;
        }
        let key = pkgfile.md5.clone().unwrap_or_else(|| pkgfile.name.clone());
        let result = cache.entry(key).or_insert_with(|| {
            // Lossy read: a non-UTF-8 byte anywhere must not disable
            // the wrapper scan (the switch idioms are ASCII, and ASCII
            // bytes survive lossy conversion verbatim).
            match std::fs::read(&pkgfile.path) {
                Ok(bytes) if is_polyglot_wrapper(&String::from_utf8_lossy(&bytes)) => T::default(),
                _ => scan(&pkgfile.path),
            }
        });
        emit(pkg, pkgfile, result, out);
    }
    counted
}

/// Python `repr()` of a string: single quotes unless the string contains `'`
/// (then double quotes, like Python), with backslashes, the active quote and
/// control characters escaped. The reference interpolates `str(list)` into
/// finding details; Rust's `{:?}` would print `["a", "b"]` instead, and a
/// hand-rolled `'{s}'` breaks on quote/backslash paths (plusky/rpmcrab#107).
pub fn python_str_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(s.len() + 2);
    out.push(quote);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || (c as u32) == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            _ => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Python `str()` of a list of strings: `['a', 'b']`.
pub fn python_str_list(items: &[&str]) -> String {
    let inner: Vec<String> = items.iter().map(|s| python_str_repr(s)).collect();
    format!("[{}]", inner.join(", "))
}

/// Python `str()` of a tuple of strings: `('a', 'b')`, with the
/// trailing comma a singleton needs (`('a',)`).
pub fn python_str_tuple(items: &[&str]) -> String {
    let inner: Vec<String> = items.iter().map(|s| python_str_repr(s)).collect();
    let joined = inner.join(", ");
    if items.len() == 1 {
        format!("({joined},)")
    } else {
        format!("({joined})")
    }
}

/// Whether `name` belongs to the MinGW cross family: `mingw32-*` or
/// `mingw64-*`. The family carries its own lint config (`mingw32.toml`,
/// installed into the Factory lint environment by the
/// mingw32/64-filesystem packages), and the checks that config covers
/// gate on this predicate (issues #511, #522).
pub fn is_mingw_package(name: &str) -> bool {
    name.starts_with("mingw32-") || name.starts_with("mingw64-")
}

/// The base arch of `arch`: a hwcaps subarch string carries its
/// microarchitecture level as a trailing `_v<level>` component
/// (`x86_64_v3`, `x86_64_v4`) and builds for the base arch, so its
/// packages ship files under the base arch's libdirs. Any string
/// without such a component is its own base arch.
pub fn base_arch(arch: &str) -> &str {
    match arch.rsplit_once('_') {
        Some((base, level))
            if level.len() > 1
                && level.as_bytes()[0] == b'v'
                && level[1..].bytes().all(|b| b.is_ascii_digit()) =>
        {
            base
        }
        _ => arch,
    }
}

/// Whether `arch` is a 64-bit RPM arch, whose native libdir is lib64
/// (`/usr/lib64`, `/lib64`). A hwcaps subarch counts as its base arch
/// (`x86_64_v3` is 64-bit). Every other arch counts as 32-bit, whose
/// native libdir is `/usr/lib` + `/lib`.
pub fn is_64bit_arch(arch: &str) -> bool {
    matches!(
        base_arch(arch),
        "x86_64"
            | "aarch64"
            | "ppc64"
            | "ppc64le"
            | "s390x"
            | "riscv64"
            | "loongarch64"
            | "ia64"
            | "mips64"
            | "mips64el"
            | "sparc64"
    )
}

/// The header defect of a Java class file, judged on the first
/// bytes actually read: fewer than 8 bytes is a truncated header,
/// any other first four bytes are bad magic (`CAFEBABE`).
/// The major version at bytes 6-7 is deliberately not judged here:
/// no openSUSE policy floor exists for it, so a well-formed header
/// at any major version is quiet on this predicate.
pub(crate) fn class_header_detail(head: &[u8]) -> Option<String> {
    if head.len() < 8 {
        Some(format!("truncated header: {} bytes", head.len()))
    } else if head[..4] != [0xCA, 0xFE, 0xBA, 0xBE] {
        Some("bad magic".to_string())
    } else {
        None
    }
}

/// The shape of a URL string, parsed by the `url` crate (WHATWG URL).
///
/// This is the one URL parser for the checks: `TagsCheck::check_url`,
/// `SpecCheck::check_invalid_url` and `SourceCheck::source_url_files`
/// all judge the same parse, instead of each splitting `scheme://netloc`
/// by hand. The variants name what each check's rule needs:
///
/// * `NotAUrl` — no scheme (`RelativeUrlWithoutBase`, or no `://` at
///   all): a bare filename, not a URL. The spec check skips it, the
///   source check counts it as local, the tags check warns (a `URL`
///   tag must be a URL).
/// * `NoHost` — a scheme is present but no host (`EmptyHost`, or a
///   parsed URL with an empty host such as `file:///tmp/x`): malformed,
///   both URL checks warn.
/// * `WithHost` — parsed with a non-empty host: the scheme and host the
///   tags check judges (allowlist, dotted host).
/// * `Malformed` — the scheme parsed but the authority did not (bad
///   port, bad IPv6 literal, bad domain characters): the tags check
///   warns (the URL is unusable), the spec check stays silent (its
///   rule is netloc presence only, and the reference's text netloc is
///   non-empty there), the source check counts it as a URL.
///
/// Deliberate divergences from the old hand-rolled splits, proven
/// against the old splits over a 46-case matrix and pinned by the
/// tests below — all on malformed inputs, all in the direction of
/// warning on a URL no parser accepts:
/// * `http://example.com:99999/`, `http://example.com:abc/` (bad port)
///   and `http://exa mple.com/` (space in the host) no longer pass
///   the tags check silent: the old text netloc carried a dot.
/// * `http://?x.y/`, `http://#a.b/` no longer pass silent either: the
///   old text netloc was the query/fragment text itself.
/// * `http://:80/`, `http://@/`, `http://user@:80/` (authority with
///   no host) now warn in the spec check: the old text netloc (`:80`,
///   `@`) was non-empty.
/// * `http://example%2Ecom/` no longer warns in the tags check: the
///   percent-decoded host is `example.com`, genuinely dotted.
/// * `https:example.com/?next=https://other.org/` is not a URL at all:
///   the `://` must follow the scheme directly, so a nested URL in the
///   query cannot supply the separator.
/// * `http:///127.0.0.999/…` (a leading slash after `://` whose parse
///   fails) is `NoHost`, not `Malformed`: the netloc is empty.
/// * `http://2130706433/`, `http://0x7f000001/` and
///   `http://example。com/` pass the tags check: WHATWG normalises
///   them to dotted hosts (`127.0.0.1`, `example.com`), where the
///   reference's text netloc carries no dot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum UrlShape {
    NotAUrl,
    NoHost,
    WithHost { scheme: String, host: String },
    Malformed,
}

/// Parse `url` with the `url` crate, classifying it for the checks
/// (see [`UrlShape`]). Only `scheme://host` forms are URLs here, and
/// the `://` must follow the scheme directly: a value without it is a
/// bare filename even when the crate parses it (`mailto:foo@bar`,
/// `http:/example.com`), and a nested URL in the query must not supply
/// it (`https:example.com/?next=https://other.org/` has an empty outer
/// authority, not `example.com` as host).
pub(crate) fn url_shape(url: &str) -> UrlShape {
    let Some(colon) = url.find(':') else {
        return UrlShape::NotAUrl;
    };
    let (scheme, after_scheme) = url.split_at(colon);
    if !is_valid_scheme(scheme) || !after_scheme.starts_with("://") {
        return UrlShape::NotAUrl;
    }
    // Text after the scheme's `://`, shared by both arms below: the
    // first `://` is the scheme's own by the check above.
    let after_sep = &after_scheme[3..];
    match url::Url::parse(url) {
        Ok(parsed) => {
            // WHATWG forgives leading slashes after `://` for special
            // schemes: `http:///tmp/x` parses with host `tmp`. The
            // reference's urlparse reads an empty netloc there (the
            // netloc ends at the first `/`), so the host counts as
            // absent — this is the `%{_sourcedir}` expansion shape
            // (`http://` + an absolute path) the spec test pins.
            if after_sep.starts_with('/') {
                return UrlShape::NoHost;
            }
            let scheme = parsed.scheme().to_string();
            match parsed.host_str() {
                Some(host) if !host.is_empty() => UrlShape::WithHost {
                    scheme,
                    host: host.to_string(),
                },
                _ => UrlShape::NoHost,
            }
        }
        Err(url::ParseError::EmptyHost) => UrlShape::NoHost,
        Err(url::ParseError::RelativeUrlWithoutBase) => UrlShape::NotAUrl,
        Err(_) => {
            // A leading slash after `://` means the authority is empty
            // even when the parse fails for another reason: WHATWG reads
            // the first path segment as an IPv4 candidate
            // (`http:///127.0.0.999/…`) and fails, but urlparse's netloc
            // is empty there, so the spec rule (netloc presence) warns.
            // The scheme is valid by construction here: an invalid one
            // returns NotAUrl above instead of reaching this arm.
            if after_sep.starts_with('/') {
                UrlShape::NoHost
            } else {
                UrlShape::Malformed
            }
        }
    }
}

/// Whether `scheme` is a valid URL scheme: an ASCII letter first, then
/// ASCII letters, digits, `+`, `-` or `.` (WHATWG scheme syntax).
fn is_valid_scheme(scheme: &str) -> bool {
    let mut chars = scheme.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_pkg_name_strips_version_and_release() {
        assert_eq!(source_pkg_name("sysconfig-0.90.5-1.2.src.rpm"), "sysconfig");
        assert_eq!(source_pkg_name("fillup-1.42-281.7.src.rpm"), "fillup");
        assert_eq!(source_pkg_name("libvirt-12.7.0-3.1.src.rpm"), "libvirt");
        assert_eq!(
            source_pkg_name("python3.14-3.14.0-1.1.src.rpm"),
            "python3.14"
        );
        // Builder-made packages carry the placeholder, which names no
        // real source package.
        assert_eq!(source_pkg_name("(none)"), "(none)");
    }

    #[test]
    fn class_header_detail_judges_magic_and_length_only() {
        assert_eq!(
            class_header_detail(b""),
            Some("truncated header: 0 bytes".to_string())
        );
        assert_eq!(
            class_header_detail(b"\xCA\xFE\xBA\xBE\x00\x00"),
            Some("truncated header: 6 bytes".to_string())
        );
        assert_eq!(
            class_header_detail(b"\xCA\xFE\xBA\xBD\x00\x00\x00\x34"),
            Some("bad magic".to_string())
        );
        assert_eq!(
            class_header_detail(b"\xCA\xFE\xBA\xBE\x00\x00\x00\x34"),
            None
        );
        assert_eq!(
            class_header_detail(b"\xCA\xFE\xBA\xBE\x00\x00\x00\x2B"),
            None
        );
        assert_eq!(
            class_header_detail(b"\xCA\xFE\xBA\xBE\x00\x00\x00\xFF"),
            None
        );
    }

    use crate::check::Check;
    use crate::checks::files::FilesCheck;
    use crate::color::Color;
    use crate::config::Config;
    use crate::filter::Filter;

    #[test]
    fn script_body_or_prog_falls_back_on_empty_body() {
        // Fixture: %post -p /bin/sh with a present-but-empty body,
        // %preun -p /bin/sh with content.
        let rpm_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/scriptlet-empty-post-1.0-1.noarch.rpm");
        let pkg = Pkg::open(&rpm_path, &std::env::temp_dir(), true).expect("open fixture pkg");
        // An empty body falls through to the -p interpreter string.
        assert_eq!(
            script_body_or_prog(&pkg, librpm::Tag::POSTIN, librpm::Tag::POSTINPROG),
            "/bin/sh"
        );
        // A non-empty body wins over the interpreter.
        assert!(
            script_body_or_prog(&pkg, librpm::Tag::PREUN, librpm::Tag::PREUNPROG)
                .contains("echo preun-body")
        );
    }

    #[test]
    fn binary_source_key_prefers_header_then_field_then_name() {
        // Header wins over the field: the fixture carries a SOURCERPM
        // tag, and a different field value must not shadow it.
        let rpm = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm");
        let mut pkg = Pkg::open_no_extract(&rpm).expect("open fixture header");
        pkg.source_rpm = Some("other-9.9-9.src.rpm".to_string());
        assert_eq!(binary_source_key(&pkg), "fcprobe-1-1.src.rpm");
        // The field stands in when the header carries no SOURCERPM:
        // a source package header has none.
        let src_rpm = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/sourceprobe-1.0-1.src.rpm");
        let mut src = Pkg::open_no_extract(&src_rpm).expect("open fixture header");
        src.source_rpm = Some("foo-1.0-1.src.rpm".to_string());
        assert_eq!(binary_source_key(&src), "foo-1.0-1.src.rpm");
        // Neither: the package keys under its own name, so it is only
        // ever its own sibling.
        src.source_rpm = None;
        assert_eq!(binary_source_key(&src), src.name.clone());
    }

    #[test]
    fn source_date_epoch_reproducible_buildhost_names_buildtime() {
        // The env value is deliberately different: under a reproducible
        // BUILDHOST the BUILDTIME is the SOURCE_DATE_EPOCH, full stop.
        assert_eq!(
            resolve_source_date_epoch(Some("reproducible"), Some(111), Some(222)),
            Some(111)
        );
        assert_eq!(
            resolve_source_date_epoch(Some("reproducible"), Some(111), None),
            Some(111)
        );
    }

    #[test]
    fn source_date_epoch_reproducible_without_buildtime_is_unknown() {
        // No fallback to the environment: the reproducible configuration
        // guarantees a BUILDTIME, so its absence leaves nothing known.
        assert_eq!(
            resolve_source_date_epoch(Some("reproducible"), None, Some(222)),
            None
        );
        // Both consumers agree: the `OffsetDateTime` form resolves
        // the same header state to no SDE.
        assert_eq!(
            source_date_epoch_from_parts(Some("reproducible"), None, Some(222)),
            None
        );
    }

    #[test]
    fn source_date_epoch_other_buildhost_uses_environment() {
        assert_eq!(
            resolve_source_date_epoch(Some("builder.example.com"), Some(111), Some(222)),
            Some(222)
        );
        assert_eq!(
            resolve_source_date_epoch(None, Some(111), Some(222)),
            Some(222)
        );
    }

    #[test]
    fn source_date_epoch_other_buildhost_without_environment_is_unknown() {
        assert_eq!(
            resolve_source_date_epoch(Some("builder.example.com"), Some(111), None),
            None
        );
        assert_eq!(resolve_source_date_epoch(None, None, None), None);
    }

    #[test]
    fn source_date_epoch_negative_or_padded_values_are_unknown() {
        // The reproducible-builds value is a non-negative decimal
        // integer: a sign, a negative value or padding is no value,
        // on the environment path and the header path alike.
        assert_eq!(parse_env_source_date_epoch(Some("-222")), None);
        assert_eq!(parse_env_source_date_epoch(Some("+222")), None);
        assert_eq!(parse_env_source_date_epoch(Some(" 222")), None);
        assert_eq!(parse_env_source_date_epoch(Some("222 ")), None);
        assert_eq!(parse_env_source_date_epoch(Some("222")), Some(222));
        assert_eq!(
            resolve_source_date_epoch(Some("reproducible"), Some(-1), Some(222)),
            None
        );
    }

    #[test]
    fn source_date_epoch_unparsable_environment_is_unknown() {
        assert_eq!(parse_env_source_date_epoch(Some("abc")), None);
        assert_eq!(parse_env_source_date_epoch(Some("")), None);
        assert_eq!(parse_env_source_date_epoch(None), None);
        assert_eq!(parse_env_source_date_epoch(Some("222")), Some(222));
    }

    #[test]
    fn macro_regex_matches_unexpanded_macro() {
        // Regression: files.rs had \\w (double-escaped) which matched a
        // literal backslash-w instead of word characters. This fails if the
        // broken form is restored.
        let re = macro_regex();
        assert!(re.is_match("%{foo}").unwrap_or(false));
        assert!(re.is_match("%foo").unwrap_or(false));
        assert!(!re.is_match("plain").unwrap_or(true));
    }

    #[test]
    fn lib_package_regex_matches_lib_names() {
        let re = lib_package_regex();
        assert!(re.is_match("libfoo").unwrap_or(false));
        assert!(re.is_match("lib64").unwrap_or(false));
        assert!(!re.is_match("foo").unwrap_or(true));
    }

    #[test]
    fn explicit_lib_package_regex_anchors_to_lib_prefix() {
        let re = explicit_lib_package_regex();
        assert!(re.is_match("libfoo").unwrap_or(false));
        assert!(re.is_match("lib64").unwrap_or(false));
        assert!(re.is_match("compat-libfoo").unwrap_or(false));
        // Suffix-only matches are not libraries: the reference fires on
        // these, we deliberately do not.
        assert!(!re.is_match("appstream-glib").unwrap_or(true));
        assert!(!re.is_match("glib2").unwrap_or(true));
        assert!(!re.is_match("foo").unwrap_or(true));
        // A versioned .so leaf still captures group 1 (stays silent).
        let caps = re.captures("libfoo.so.2").unwrap().unwrap();
        assert!(caps.get(1).is_some());
    }

    #[test]
    fn script_body_or_prog_prefers_body_over_interpreter() {
        // B2: the reference is `pkg[POSTIN] or pkg.scriptprog(POSTINPROG)` --
        // the body wins. The ldconfig fixture has a %post body plus
        // `%post -p /sbin/ldconfig`; returning the interpreter here would be
        // the inverted precedence.
        let rpm = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/parity/pkg/inputs/ldconfig-test-1.0-1.noarch.rpm"
        );
        let dir = std::env::temp_dir().join("rpmcrab-script-body-or-prog");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("tmpdir");
        let pkg =
            crate::pkg::Pkg::open(std::path::Path::new(rpm), &dir, true).expect("fixture opens");
        let body = script_body_or_prog(&pkg, librpm::Tag::POSTIN, librpm::Tag::POSTINPROG);
        assert!(
            !body.contains("/sbin/ldconfig"),
            "body won, not the -p interpreter: {body:?}"
        );
        assert!(!body.is_empty(), "fixture has a %post body");
    }

    #[test]
    fn python_str_list_matches_python_repr() {
        // B9: the reference prints Python repr (['a']), not Rust Debug (["a"]).
        assert_eq!(python_str_list(&["a"]), "['a']");
        assert_eq!(python_str_list(&["a", "b"]), "['a', 'b']");
        assert_eq!(python_str_list(&[]), "[]");
    }

    #[test]
    fn python_str_repr_matches_python() {
        assert_eq!(python_str_repr("plain"), "'plain'");
        assert_eq!(python_str_repr("/bin/it's"), r#""/bin/it's""#);
        assert_eq!(python_str_repr("/bin/bs\\x"), r"'/bin/bs\\x'");
        assert_eq!(python_str_repr("both'and\"q"), r#"'both\'and"q'"#);
        assert_eq!(
            python_str_list(&["/bin/it's", "/bin/bs\\x"]),
            r#"["/bin/it's", '/bin/bs\\x']"#
        );
    }

    #[test]
    fn python_str_tuple_matches_python_repr() {
        // B9: the reference prints str of a tuple (('a', 'ad')).
        assert_eq!(python_str_tuple(&["a", "ad"]), "('a', 'ad')");
        assert_eq!(python_str_tuple(&["a"]), "('a',)");
        assert_eq!(python_str_tuple(&[]), "()");
    }

    #[test]
    fn shared_regexes_have_no_double_escaping() {
        // Regression: files.rs had \\.so, [\\d-], and \\w (double-escaped
        // in raw strings). The Debug format escapes backslashes, so a correct
        // single-backslash pattern appears as \\ in debug output, while a
        // double-backslash (broken) pattern appears as \\\\. This fails
        // if the broken forms are restored.
        let macro_dbg = format!("{:?}", macro_regex());
        let lib_dbg = format!("{:?}", lib_package_regex());
        assert!(
            !macro_dbg.contains("\\\\"),
            "macro_regex double-escaped: {macro_dbg}"
        );
        assert!(
            !lib_dbg.contains("\\\\"),
            "lib_package_regex double-escaped: {lib_dbg}"
        );
    }

    fn test_config() -> Config {
        // Load the bundled defaults so the check sees the same configuration
        // as the real binary (empty Config::default would leave regexes like
        // MetaPackageRegexp empty, matching everything).
        let defaults: toml::Table = toml::from_str(include_str!("../../data/configdefaults.toml"))
            .expect("parse configdefaults");
        Config {
            configuration: defaults,
            ..Default::default()
        }
    }

    #[test]
    fn ldconfig_p_interpreter_satisfies_check() {
        // #1602: %post -p /sbin/ldconfig with a body that does not call
        // ldconfig must NOT emit postin-without-ldconfig. The fixture RPM has
        // a .so file and scriptlets whose -p interpreter is /sbin/ldconfig.
        // Reverting to the stub scriptprog (or the reference body-only search)
        // makes this fail.
        let rpm = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/parity/pkg/inputs/ldconfig-test-1.0-1.noarch.rpm"
        );
        let dir = std::env::temp_dir().join("rpmcrab-ldconfig-test");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("tmpdir");
        let pkg = Pkg::open(std::path::Path::new(rpm), &dir, true).expect("open fixture");
        assert_eq!(pkg.scriptprog(librpm::Tag::POSTINPROG), "/sbin/ldconfig");

        let config = test_config();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let mut check = FilesCheck::new(&config);
        check.check(&pkg, &config, &mut out);
        let names: Vec<&str> = out.results().iter().map(|(n, _)| n.as_str()).collect();
        assert!(
            !names.contains(&"postin-without-ldconfig"),
            "unexpected postin-without-ldconfig: {names:?}"
        );
        assert!(
            !names.contains(&"postun-without-ldconfig"),
            "unexpected postun-without-ldconfig: {names:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn devel_regexes_share_one_keyword_set() {
        // T5: the three devel-name regexes are built from one keyword
        // list; the built patterns must stay byte-identical to the
        // literals they replace, or the callers' match behaviour moves.
        assert_eq!(
            devel_regex().as_str(),
            r"(.*)-(debug(info|source)?|devel|headers|source|static|prof)$"
        );
        assert_eq!(
            devel_infix_regex().as_str(),
            r"(.*)-(debug(info|source)?|devel|headers|source|static|prof)-"
        );
        assert_eq!(
            devel_underscore_regex().as_str(),
            r"(.*)-(debug(info|source)?|devel|headers|source|static|prof)_"
        );
    }

    #[test]
    fn lib_regexes_share_one_name_prefix() {
        assert_eq!(
            lib_package_regex().as_str(),
            r"(?i)(?:^(?:compat-)?lib.*?(\.so.*)?|libs?[\d-]*)$"
        );
        assert_eq!(
            explicit_lib_package_regex().as_str(),
            r"(?i)(?:^(?:compat-)?lib.*?(\.so.*)?|^libs?[\d-]*)$"
        );
    }

    #[test]
    fn file_kind_predicates_agree_on_libmagic_spellings() {
        assert!(is_elf_file("ELF 64-bit LSB executable, x86-64"));
        assert!(is_elf_file("ELF 32-bit MSB shared object"));
        assert!(!is_elf_file("ASCII text"));
        assert!(!is_elf_file(""));
        // Bare "ELF" never occurs in real file(1) output — the canonical
        // spelling always carries a trailing description ("ELF 64-bit ...").
        assert!(!is_elf_file("ELF"));
        assert!(is_posix_shell_script(
            "POSIX shell script, ASCII text executable"
        ));
        assert!(!is_posix_shell_script(
            "Bourne-Again shell script, ASCII text executable"
        ));
        assert!(is_bash_script(
            "Bourne-Again shell script, ASCII text executable"
        ));
        assert!(!is_bash_script("POSIX shell script, ASCII text executable"));
        assert!(is_text_file("ASCII text"));
        assert!(is_text_file("UTF-8 Unicode text"));
        assert!(!is_text_file("Khronos KTX texture"));
        assert!(is_elf_bytes(b"\x7fELF\x02\x01\x01\x00"));
        assert!(!is_elf_bytes(b"#!/bin/sh"));
    }

    #[test]
    fn e3_self_var_assignment_rejects_digit_leading_name() {
        assert_eq!(self_var_assignment("argv0=$0"), Some("argv0".to_string()));
        assert_eq!(self_var_assignment("1x=$0"), None);
        assert_eq!(
            self_var_assignment("export argv0=$0"),
            Some("argv0".to_string())
        );
    }

    #[test]
    fn e3_exec_self_target_with_self_arg_is_not_a_switch() {
        assert!(!exec_switch("exec $0 $0", &[]));
        assert!(!exec_switch("exec ${0} ${0}", &[]));
        assert!(exec_switch("exec wish $0", &[]));
    }

    #[test]
    fn wrapper_line_start_exec() {
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\nexec wish \"$0\" -- \"$@\"\nset appvers {1.0}\n"
        ));
    }

    #[test]
    fn wrapper_eval_exec() {
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\n#! -*-perl-*-\n# comment\neval 'exec perl -wSx \"$0\" \"$@\"'\nif 0;\n"
        ));
    }

    #[test]
    fn wrapper_midline_exec() {
        assert!(is_polyglot_wrapper(
            "#! /bin/sh\n\n//bin/true && exec stap -g $0 ${1+\"$@\"}\nprobe begin {}\n"
        ));
    }

    #[test]
    fn wrapper_argv0_indirection() {
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\n# Tcl ignores the next line\nif test x; then\n  echo v;\n  exit;\nfi;\nargv0=$0;\nexec 'wish' \"$argv0\" -- \"$@\"\n"
        ));
    }

    #[test]
    fn shell_reexec_is_not_wrapper() {
        // A re-exec under another shell is still shell, not a switch.
        for shell in ["sh", "dash", "bash", "ksh", "zsh"] {
            assert!(
                !is_polyglot_wrapper(&format!("#!/bin/sh\nexec {shell} \"$0\" \"$@\"\n")),
                "{shell} re-exec must not count as a wrapper"
            );
        }
        assert!(!is_polyglot_wrapper(
            "#!/bin/sh\nexec /bin/zsh \"$0\" \"$@\"\n"
        ));
    }

    #[test]
    fn wrapper_braced_self_var_indirection() {
        // `${0}` binds the self variable just like `$0`, quoted or not.
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\nargv0=${0}\nexec 'wish' \"$argv0\" -- \"$@\"\n"
        ));
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\nargv0=\"${0}\"\nexec 'wish' \"$argv0\" -- \"$@\"\n"
        ));
    }

    #[test]
    fn wrapper_export_local_self_var() {
        // export-/local-prefixed self-var assignments feed the
        // indirection form, like a bare assignment.
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\nexport argv0=$0;\nexec 'wish' \"$argv0\" -- \"$@\"\n"
        ));
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\nlocal argv0=$0\nexec 'wish' \"$argv0\" -- \"$@\"\n"
        ));
        // A longer variable name merely starting with "export" is not
        // a keyword prefix: the full name still works.
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\nexportfoo=$0\nexec 'wish' \"$exportfoo\"\n"
        ));
    }

    #[test]
    fn wrapper_switch_on_line_16_is_plain_shell() {
        // The 15-line window counts code lines only: a switch on code
        // line 16 is past the window and must not count as a wrapper.
        // (A 15 -> 100 mutant would catch this switch and fail here.)
        let mut content = String::from("#!/bin/sh\n");
        for i in 0..15 {
            content.push_str(&format!("VAR{i}=x\n"));
        }
        content.push_str("exec wish \"$0\" \"$@\"\n");
        assert!(!is_polyglot_wrapper(&content));
    }

    #[test]
    fn wrapper_negatives_without_switch_shape() {
        // variable_x needs both -x and $0: a $0 without -x, and a -x
        // without $0, are not wrapper-style.
        assert!(!is_polyglot_wrapper("#!/bin/sh\n$foo -y $0\n"));
        assert!(!is_polyglot_wrapper("#!/bin/sh\n$ruby -x foo\n"));
        // bare_interp needs $0 too: a bare interpreter line without it
        // is not wrapper-style.
        assert!(!is_polyglot_wrapper("#!/bin/sh\nwish \"$@\"\n"));
    }

    #[test]
    fn wrapper_bare_interp() {
        assert!(is_polyglot_wrapper(
            "#!/bin/sh \n# the following line is evaluated by sh but ignored by tcl \nwishwn \"$0\" \"$@\" &\nexec true\n"
        ));
    }

    #[test]
    fn wrapper_variable_x() {
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\nfor ruby in foo; do\n  $ruby -x $0 \"$@\"\ndone\n"
        ));
    }

    #[test]
    fn wrapper_past_comments_not_past_code_limit() {
        let mut content = String::from("#!/bin/sh\n");
        for _ in 0..12 {
            content.push_str("# filler comment\n");
        }
        content.push_str("SPACK_PYTHON=python3\n");
        content.push_str("exec \"${SPACK_PYTHON}\" \"$0\" \"$@\"\n");
        assert!(is_polyglot_wrapper(&content));
    }

    #[test]
    fn plain_shell_is_not_wrapper() {
        assert!(!is_polyglot_wrapper(
            "#!/bin/sh\n# comment\nTESTBINDIR=/x\nfunction run_test()\n{\necho hi\n}\n"
        ));
    }

    #[test]
    fn self_exec_is_not_wrapper() {
        assert!(!is_polyglot_wrapper("#!/bin/sh\nexec sh \"$0\" \"$@\"\n"));
        assert!(!is_polyglot_wrapper("#!/bin/sh\nexec \"$0\" \"$@\"\n"));
    }

    #[test]
    fn exec_redirect_only_is_not_wrapper() {
        assert!(!is_polyglot_wrapper(
            "#!/bin/sh\nexec < /dev/console >/dev/console 2>&1\n"
        ));
    }

    #[test]
    fn wrapper_argv0_indirection_with_continuation() {
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\n# Tcl ignores the next line -*- tcl -*- \\\nif test x; then\n  echo v;\n  exit;\nfi;\nargv0=$0; \\\nexec 'wish' \"$argv0\" -- \"$@\"\n"
        ));
    }

    #[test]
    fn wrapper_past_eleven_code_lines() {
        assert!(is_polyglot_wrapper(
            "#!/bin/sh\n=begin &>/dev/null\nexport LC_ALL=\"en_US.UTF-8\"\nexport LANG=\"en_US.UTF-8\"\nruby=\"\"\nfor bundler in foo; do\n  if [ -x \"$bundler\" ]; then\n    ruby=\"$bundler\"\n    break\n  fi\ndone\nexec $ruby -x $0 \"$@\"\n"
        ));
    }

    #[test]
    fn template_suffixes() {
        assert!(is_template_script("/usr/share/doc/x/meas.sh.skel"));
        assert!(is_template_script(
            "/var/lib/warewulf/overlays/mkfs/20-mkfs.sh.ww"
        ));
        assert!(is_template_script(
            "/usr/share/hdf5_examples/testh5fc.sh.in"
        ));
        assert!(!is_template_script("/usr/bin/bad.sh"));
        assert!(!is_template_script("/usr/bin/login"));
        assert!(!is_template_script("/usr/share/pgaccess/pgaccess.tcl"));
    }
}

#[cfg(test)]
mod sde_tests {
    use super::source_date_epoch_from_parts;

    // 2026-10-28 09:30:00 UTC.
    const SDE: i64 = 1_793_179_800;

    #[test]
    fn reproducible_header_wins_over_env() {
        let got = source_date_epoch_from_parts(Some("reproducible"), Some(SDE), Some(1)).unwrap();
        assert_eq!(got.unix_timestamp(), SDE);
        assert_eq!((got.hour(), got.minute(), got.second()), (9, 30, 0));
    }

    #[test]
    fn reproducible_header_without_env() {
        let got = source_date_epoch_from_parts(Some("reproducible"), Some(SDE), None).unwrap();
        assert_eq!(got.unix_timestamp(), SDE);
    }

    #[test]
    fn other_buildhost_falls_back_to_env() {
        // A BUILDTIME under any other BUILDHOST is a wall-clock build
        // time, not SDE: the environment value rules.
        let got =
            source_date_epoch_from_parts(Some("buildhost.example"), Some(SDE), Some(42)).unwrap();
        assert_eq!(got.unix_timestamp(), 42);
    }

    #[test]
    fn reproducible_without_buildtime_is_unknown() {
        // The reproducible configuration guarantees a BUILDTIME, so
        // its absence leaves no known SDE: the environment value
        // cannot stand in for it.
        assert!(source_date_epoch_from_parts(Some("reproducible"), None, Some(42)).is_none());
    }

    #[test]
    fn no_source_no_sde() {
        assert!(source_date_epoch_from_parts(Some("buildhost.example"), Some(SDE), None).is_none());
        assert!(source_date_epoch_from_parts(None, None, None).is_none());
    }

    #[test]
    fn out_of_range_epoch_is_no_sde() {
        assert!(source_date_epoch_from_parts(Some("reproducible"), Some(i64::MAX), None).is_none());
    }

    #[test]
    fn e2_python_str_repr_escapes_newline() {
        // shared.rs:334 delete `'\n'` arm: newline keeps `\n`, not `\x0a`.
        assert_eq!(super::python_str_repr("a\nb"), "'a\\nb'");
    }

    /// The pinned URL matrix for [`url_shape`]: every case the old
    /// hand-rolled splits pinned, plus the deliberate divergences
    /// (see [`UrlShape`]).
    #[test]
    fn url_shape_classifies_pinned_cases() {
        fn shape(url: &str) -> String {
            match super::url_shape(url) {
                super::UrlShape::NotAUrl => "not-a-url".to_string(),
                super::UrlShape::NoHost => "no-host".to_string(),
                super::UrlShape::WithHost { scheme, host } => {
                    format!("host:{scheme}:{host}")
                }
                super::UrlShape::Malformed => "malformed".to_string(),
            }
        }
        let cases: &[(&str, &str)] = &[
            // Pinned by the old splits' tests.
            ("https://example.com/foo.tar.gz", "host:https:example.com"),
            ("codequery-0.08.tar.gz", "not-a-url"),
            ("obs://build/foo", "host:obs:build"),
            ("http://", "no-host"),
            ("http://?query", "no-host"),
            ("http://#frag", "no-host"),
            (
                "https://example.com/foo-1.0.tar.gz",
                "host:https:example.com",
            ),
            // Scheme case is normalised by the parser.
            ("HTTP://EXAMPLE.COM/x", "host:http:example.com"),
            // No `://`: not a URL even when the crate parses it.
            ("mailto:foo@bar", "not-a-url"),
            ("http:/example.com", "not-a-url"),
            // A nested URL in the query must not supply the
            // separator: the outer authority is empty.
            ("https:example.com/?next=https://other.org/", "not-a-url"),
            ("foo:bar://x", "not-a-url"),
            ("a:b", "not-a-url"),
            ("", "not-a-url"),
            ("://foo", "not-a-url"),
            ("1http://example.com", "not-a-url"),
            // Empty-host authorities the old split stayed silent on.
            // `http:///tmp/...` is the `%{_sourcedir}` expansion shape:
            // WHATWG forgives the leading slashes and reads host `tmp`,
            // urlparse reads an empty netloc.
            ("http:///tmp/.tmpABC123/f0.tar.gz", "no-host"),
            ("http:////tmp/x", "no-host"),
            // A parse error after `://` with a leading slash still
            // has an empty netloc: WHATWG fails reading the first
            // path segment as IPv4.
            ("http:///127.0.0.999/foo.tar.gz", "no-host"),
            ("obs:///path", "no-host"),
            ("file:///tmp/x", "no-host"),
            ("http://:80/", "no-host"),
            ("http://@/", "no-host"),
            ("http://user@:80/", "no-host"),
            ("http://?x.y/", "no-host"),
            ("http://#a.b/", "no-host"),
            // Malformed authorities the old split stayed silent on.
            ("http://example.com:99999/", "malformed"),
            ("http://example.com:abc/", "malformed"),
            ("http://exa mple.com/", "malformed"),
            ("http://[::1/", "malformed"),
            ("gopher://example.com:99999/", "malformed"),
            // Valid hosts, including userinfo, ports, IDNA and IPv6.
            ("http://user:pass@example.com/", "host:http:example.com"),
            ("ftp://ftp.example.com/pub/", "host:ftp:ftp.example.com"),
            ("http://example.com:80/", "host:http:example.com"),
            ("https://example.com.", "host:https:example.com."),
            ("https://localhost/x", "host:https:localhost"),
            ("http://127.0.0.1/", "host:http:127.0.0.1"),
            ("http://[::1]/", "host:http:[::1]"),
            ("http://münchen.de/", "host:http:xn--mnchen-3ya.de"),
            ("http://example%2Ecom/", "host:http:example.com"),
            // WHATWG normalises numeric/hex IPv4 and the ideographic
            // full stop to dotted hosts: accepted, deliberately (the
            // reference's text netloc carries no dot there).
            ("http://2130706433/", "host:http:127.0.0.1"),
            ("http://0x7f000001/", "host:http:127.0.0.1"),
            ("http://example。com/", "host:http:example.com"),
            ("http://example.com?x", "host:http:example.com"),
            ("http://example.com#frag", "host:http:example.com"),
            (
                "https://example.com:443/path?q=1#f",
                "host:https:example.com",
            ),
        ];
        for (url, expected) in cases {
            assert_eq!(shape(url), *expected, "url {url:?}");
        }
    }
}
