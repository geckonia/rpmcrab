//! `SpecCheck`: spec-file validation, ported from rpmlint's `SpecCheck.py`.
//!
//! Covers the reference's `add_info` call sites: the per-line checks (sections,
//! buildroot usage, `%setup`/`%autosetup`/`%autopatch`, applied patches,
//! preamble tags, dependencies, changelog/files-section rules,
//! deprecated grep, `Group` validity, macros in comments, the
//! python helpers, forbidden control characters, the
//! `update-desktop-files` deprecation) and the whole-package checks
//! (`BuildRoot` tag, missing sections, superfluous `%clean`, multiple
//! `%changelog`, depgen, patch fuzz,
//! `%ifarch`-applied and unapplied patches), plus the two
//! checks that need the `rpm` tool or the spec parser (`specfile-error`,
//! `specfile-warning`, `invalid-url`), skipped in mini mode.
//!
//! Two upstream fixes ship as fixed behaviour: `#1600` (a trailing
//! line-continuation `\` on `BuildArch: noarch`) and `#1601` (quote-aware
//! `#` comment detection for `macro-in-comment`). `macro-in-comment`
//! (`#442`, `#482`) errors on every unescaped macro mention in a
//! comment, plain references included: rpm expands macros on a comment
//! line before treating it as a comment, so a mention whose expansion
//! runs to several lines leaks its tail into live spec text or shell.
//! The effectful expansions rpm performs while parsing — shell
//! (`%(...)`), Lua (`%{lua:...}`), macro-file (`%{load:...}`) and the
//! executing directives (`%define`, `%global`, `%undefine`, `%lua`,
//! `%load` and the braced `%{define:...}`, `%{global:...}`,
//! `%{undefine:...}`, `%{error:...}` forms), including ones an enclosing
//! `%{expand:...}` makes live by re-expanding escaped `%%` runs — are
//! the sharp end of the same hazard. Spec-syntax keywords (section
//! headers, `%files` directives, conditional keywords) are not macro
//! mentions and stay quiet, as do `%%` escapes and the
//! conditional-with-text form `%{?name:text}`. The
//! openSUSE-only
//! `obsolete-suse-version-check` / `invalid-suse-version-check` are part of
//! the reference flavour and are implemented. Deliberate divergences are
//! ledgered in `tests/parity/divergences.toml`. `sle-version-check` is a
//! port-only audit flag over `%sle_version` / `%sles_version`
//! comparisons (geckonia/rpmcrab#1648): the reference has no such check.
//!
//! Eleven findings have no reference counterpart: `translated-description` for
//! `%description -l <lang>` (upstream feature request
//! rpm-software-management/rpmlint#2), `sle-version-check` for
//! `%sle_version` / `%sles_version` comparisons, `update-desktop-files-in-requires-post` for `update-desktop-files` in
//! `Requires(post)`, `python-pytest-without-pytest-arch` for
//! a plain `%pytest` in the `%check` section of an archful Python
//! package,
//! `dead-configure-flag` for known-dead `%configure` flags,
//! `obsolete-scriptlet-macro` for obsolete desktop/mime/icon-cache
//! scriptlet macros, `suse-version-gt-guard` for bare `>`
//! guards on the current `%suse_version` series and on
//! `%sle_version` / `%sles_version`,
//! and `parse-time-construct-in-tag` for parse-time constructs in
//! preamble tag values, and `buildroot-write-in-check` for
//! buildroot mutations in `%check`, and
//! `rust-tier1-arches-empty-fallback` for empty/undefined fallbacks
//! around `%{rust_tier1_arches}`, and
//! `redundant-gcc-cxx-with-kf6-extra-cmake-modules` for a `gcc-c++`
//! BuildRequires made redundant by `kf6-extra-cmake-modules`. Two
//! more are rpmcrab-new: `patch-version-macro`, a `Patch:` file name
//! carrying `%{version}` in any spelling that expands to the version, and
//! `patch-tag`, the `PATCH-*` tag above a `Patch:` line missing, not naming
//! the file, or citing no reference for an UPSTREAM tag. Both are whole-file:
//! unlike the geectl commit gate they replace, they fire on every offending
//! line, pre-existing ones included. Two more read the sources (#1659,
//! #1660): `qtsql-driver-without-requires` for a `QSqlDatabase::addDatabase`
//! driver without its matching `qt6-sql-*` `Requires:`, and
//! `qml-import-without-requires` for a QML import without its
//! `qt6qmlimport()` `Requires:`, minus the package's own module. Both run on
//! the SRPM's sources only — loose files and archive members, one nesting
//! level, test directories skipped — so a bare spec stays quiet: it has no
//! sources to grep.
//!

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::io::{Read, Seek, SeekFrom};
use std::path::Path;
use std::process::Stdio;

use fancy_regex::Regex;
use opensuse_spec_model::document::parse_document;
use opensuse_spec_model::spec::{
    ConditionalKind, ParserDirectiveKind, TagLine, TagNumber, parse_directive_line, parse_tag_line,
};

use crate::check::{Check, add_info, spec_add_info};
use crate::checks::shared::{UrlShape, macro_regex, url_shape};
use crate::checks::source::prebuilt;
use crate::config::Config;
use crate::filter::Filter;
use crate::level::Level;
use crate::pkg::dep::{
    first_dep_token, has_forbidden_controlchars, has_forbidden_controlchars_deps,
    is_parenthesized_versioned, is_rich_dep_expr, parse_dep_expr, parse_deps,
};
use crate::pkg::spec::SpecPkg;
use crate::pkg::{Pkg, init as pkg_init};
use crate::tools::{Tool, ToolSource, spawn_with_retry, test_source};
use std::sync::OnceLock;

static APPLIED_PATCH_RPM420_RE: OnceLock<Regex> = OnceLock::new();
fn applied_patch_rpm420_re() -> &'static Regex {
    APPLIED_PATCH_RPM420_RE.get_or_init(|| Regex::new(r"^%patch(\d+)").expect("static regex"))
}

static APPLIED_PATCH_RE: OnceLock<Regex> = OnceLock::new();
fn applied_patch_re() -> &'static Regex {
    APPLIED_PATCH_RE.get_or_init(|| Regex::new(r"^%patch\s*(\d*)").expect("static regex"))
}

static APPLIED_PATCH_P_RE: OnceLock<Regex> = OnceLock::new();
fn applied_patch_p_re() -> &'static Regex {
    APPLIED_PATCH_P_RE.get_or_init(|| Regex::new(r"\s-P\s*(\d+)\b").expect("static regex"))
}

static APPLIED_PATCH_PIPE_RE: OnceLock<Regex> = OnceLock::new();
fn applied_patch_pipe_re() -> &'static Regex {
    APPLIED_PATCH_PIPE_RE
        .get_or_init(|| Regex::new(r"\s%\{PATCH(\d+)\}\s*(%\{?__)?patch\b").expect("static regex"))
}

static APPLIED_PATCH_I_RE: OnceLock<Regex> = OnceLock::new();
fn applied_patch_i_re() -> &'static Regex {
    APPLIED_PATCH_I_RE.get_or_init(|| {
        Regex::new(r"(?:%\{?__)?patch\}?.*?\s+(?:<|-i)\s+%\{PATCH(\d+)\}").expect("static regex")
    })
}

static SUSE_VERSION_RE: OnceLock<Regex> = OnceLock::new();
fn suse_version_re() -> &'static Regex {
    SUSE_VERSION_RE.get_or_init(|| {
        Regex::new(r"%({|{\?)?suse_version}?\s*(?P<op>[<>=]+)\s*(?P<version>\d+)")
            .expect("static regex")
    })
}

static SLE_VERSION_RE: OnceLock<Regex> = OnceLock::new();
fn sle_version_re() -> &'static Regex {
    SLE_VERSION_RE.get_or_init(|| {
        Regex::new(r"%({|{\?)?(sles|sle)_version}?\s*(?P<op>[!<>=]+)\s*(?P<version>\d+)")
            .expect("static regex")
    })
}

static MAKE_CHECK_RE: OnceLock<Regex> = OnceLock::new();
fn make_check_re() -> &'static Regex {
    MAKE_CHECK_RE
        .get_or_init(|| Regex::new(r"(^|\s|%{?__)make}?\s+(check|test)").expect("static regex"))
}

static WITH_MACRO_EMPTY_RE: OnceLock<Regex> = OnceLock::new();
fn with_macro_empty_re() -> &'static Regex {
    WITH_MACRO_EMPTY_RE
        .get_or_init(|| Regex::new(r"%\{!?\?(?:with|without)[\s:}]").expect("static regex"))
}

static CMAKE_KF_RE: OnceLock<Regex> = OnceLock::new();
fn cmake_kf_re() -> &'static Regex {
    CMAKE_KF_RE.get_or_init(|| Regex::new(r"^\s*%cmake_kf[56]\b").expect("static regex"))
}

static BUILD_TESTING_RE: OnceLock<Regex> = OnceLock::new();
fn build_testing_re() -> &'static Regex {
    BUILD_TESTING_RE.get_or_init(|| {
        Regex::new(r#"-DBUILD_TESTING(?::[A-Za-z]+)?\s*=\s*([^\s"']+)"#).expect("static regex")
    })
}

static DEAD_CONFIGURE_FLAG_RE: OnceLock<Regex> = OnceLock::new();
/// A known-dead `%configure` flag (`--with-largefile`,
/// `--enable-dependency-tracking`) as a word in a shell line:
/// not after a `#` comment start, and not glued to a longer option.
fn dead_configure_flag_re() -> &'static Regex {
    DEAD_CONFIGURE_FLAG_RE.get_or_init(|| {
        Regex::new(r"^[^#]*?(?:^|[\s;&|!()])(--with-largefile|--enable-dependency-tracking)(?![A-Za-z0-9_-])")
            .expect("static regex")
    })
}

static RPM_BUILDROOT_RE: OnceLock<Regex> = OnceLock::new();
fn rpm_buildroot_re() -> &'static Regex {
    RPM_BUILDROOT_RE.get_or_init(|| {
        Regex::new(r"^[^#]*?(?:(\\*)\${?RPM_BUILD_ROOT}?|(%+){?buildroot}?)").expect("static regex")
    })
}

/// One buildroot token, unanchored: the token arm of `RPM_BUILDROOT_RE`
/// with the same capture groups (1 = escaping backslashes, 2 = escaping
/// `%`s), for walking every token on a line.
static BUILDROOT_TOKEN_RE: OnceLock<Regex> = OnceLock::new();
fn buildroot_token_re() -> &'static Regex {
    BUILDROOT_TOKEN_RE.get_or_init(|| {
        Regex::new(r"(\\*)\${?RPM_BUILD_ROOT}?|(%+){?buildroot}?").expect("static regex")
    })
}

/// An assignment a buildroot reference can lead the value of: a `name=`
/// pair at a token boundary (line start, whitespace or a shell
/// separator), the name optionally carrying a configure-style `--`
/// prefix. The pattern anchors at the end of the examined prefix, so
/// the `=` directly precedes the reference.
static BUILDROOT_ASSIGN_EQ_RE: OnceLock<Regex> = OnceLock::new();
fn buildroot_assign_eq_re() -> &'static Regex {
    BUILDROOT_ASSIGN_EQ_RE.get_or_init(|| {
        Regex::new(r"(?:^|[\s;(])(?:--)?[A-Za-z_][A-Za-z0-9_-]*=$").expect("static regex")
    })
}

/// The space-separated configure form: a `--name` option followed only
/// by whitespace up to the reference (`--prefix $RPM_BUILD_ROOT/usr`).
static BUILDROOT_ASSIGN_SPACE_RE: OnceLock<Regex> = OnceLock::new();
fn buildroot_assign_space_re() -> &'static Regex {
    BUILDROOT_ASSIGN_SPACE_RE
        .get_or_init(|| Regex::new(r"(?:^|\s)--[A-Za-z][A-Za-z0-9_-]*\s+$").expect("static regex"))
}

static LIBDIR_RE: OnceLock<Regex> = OnceLock::new();
fn libdir_re() -> &'static Regex {
    LIBDIR_RE.get_or_init(|| Regex::new(r"%{?_lib(?:dir)?\}?\b").expect("static regex"))
}

/// `%description -l <lang>`: the `-l` flag with its language (upstream
/// rpm-software-management/rpmlint#2). `-l` glued to the language (`-lfi`)
/// is not the flag form and stays quiet.
static DESCRIPTION_LANG_RE: OnceLock<Regex> = OnceLock::new();
fn description_lang_re() -> &'static Regex {
    DESCRIPTION_LANG_RE
        .get_or_init(|| Regex::new(r"^%description\b.*\s-l\s+(\S+)").expect("static regex"))
}

/// `Pkg.RPM_SCRIPTLETS` (`pkg.py:59-63`).
const RPM_SCRIPTLETS: &[&str] = &[
    "pre",
    "post",
    "preun",
    "postun",
    "pretrans",
    "posttrans",
    "trigger",
    "triggerin",
    "triggerprein",
    "triggerun",
    "triggerpostun",
    "verifyscript",
    "filetriggerin",
    "filetrigger",
    "filetriggerun",
    "filetriggerpostun",
    "transfiletriggerin",
    "transfiletrigger",
    "transfiletriggerun",
    "transfiletriggerun",
    "transfiletriggerpostun",
];

/// The section headers `SpecCheck` walks (`section_regexs` in
/// the reference: the script sections plus `RPM_SCRIPTLETS`).
/// The set is the reference's, narrower than the spec model's
/// section set (`%conf`, `%sourcelist`, ... open no section
/// here); the directive grammar itself is the model's
/// (`parse_directive_line`, #1797).
const SECTION_NAMES: &[&str] = &[
    "build",
    "changelog",
    "check",
    "clean",
    "description",
    "files",
    "install",
    "package",
    "prep",
];

/// The section a line opens, with the text after the section
/// word: a directive at column zero whose name is a walked
/// section or scriptlet. The reference grammar anchors the
/// header at column zero and ends the word at whitespace or
/// the end of the line; both are preserved.
fn spec_section(line: &str) -> Option<(&str, &str)> {
    let directive = parse_directive_line(line)?;
    if directive.indent != 0 {
        return None;
    }
    if SECTION_NAMES.contains(&directive.name) || RPM_SCRIPTLETS.contains(&directive.name) {
        Some((directive.name, directive.rest))
    } else {
        None
    }
}

/// The section a line opens for the Qt collectors
/// (`collect_plain_requires`, `collect_own_qml_uris`), by its
/// canonical name. Distinct from `spec_section`: the walked
/// set above is the reference's exact-case set, but the Qt
/// collectors' deleted section pattern matched
/// case-insensitively, and `rpmspec` reads section names
/// case-insensitively over rpm's whole section set
/// (`%DESCRIPTION`, `%FILES`, `%conf`, `%sepolicy`, ...), so
/// they classify through the spec model's canonical section
/// name. The column-zero anchor and the exact-token
/// boundary are preserved: an indented header or a lookalike
/// macro line (`%files-foo`) opens no section.
fn qt_section(line: &str) -> Option<&'static str> {
    let directive = parse_directive_line(line)?;
    if directive.indent != 0 {
        return None;
    }
    directive.section_name()
}

/// The section classes the Qt collectors distinguish, as a set
/// of the classes a line may stand in. A conditional's arms are
/// read as declared (a `Requires:` inside a conditional counts,
/// whichever way the condition falls), so the class is a set:
/// a section header inside one arm must not leak into its
/// sibling arm, and after `%endif` every arm's ending class is
/// possible. Only `%package` is a preamble, only `%files` is
/// the files list, and every other section in rpm's set is
/// neither.
const QT_PREAMBLE: u8 = 1;
const QT_FILES: u8 = 2;
const QT_OTHER: u8 = 4;

/// What one line is for the Qt collectors: collectable content,
/// a section/conditional/parser directive line (never itself a
/// `Requires:` or a `%files` entry, whatever path or tag shape
/// its arguments carry), or macro-body text.
#[derive(Clone, Copy, PartialEq, Eq)]
enum QtLineKind {
    Content,
    Directive,
    Body,
}

/// One line's Qt-collector state: its kind and the set of
/// section classes it may stand in.
#[derive(Clone, Copy)]
struct QtLineState {
    kind: QtLineKind,
    possible: u8,
}

impl QtLineState {
    fn in_preamble(self) -> bool {
        self.possible & QT_PREAMBLE != 0
    }

    fn in_files(self) -> bool {
        self.possible & QT_FILES != 0
    }
}

/// One open conditional for the Qt collectors: the section
/// classes at the opener, restored for every sibling arm
/// (`%elif`/`%else`), the ending classes of the arms already
/// completed, merged back at `%endif`, and whether the
/// `%else` arm has been seen (without one, the classes at the
/// opener are themselves a possible ending).
struct QtConditionalFrame {
    entry: u8,
    completed_arms: u8,
    has_else: bool,
}

/// Whether a line continues onto the next: an odd run of
/// trailing backslashes, the line terminator stripped first.
/// An even run is escaped backslashes and a backslash followed
/// by blanks is an escaped blank; neither continues, as
/// `rpmspec` reads a `%define` body.
fn qt_line_continues(line: &str) -> bool {
    let line = line.strip_suffix('\n').unwrap_or(line);
    let line = line.strip_suffix('\r').unwrap_or(line);
    line.bytes().rev().take_while(|b| *b == b'\\').count() % 2 == 1
}

/// Classify every line for the Qt collectors
/// (`collect_plain_requires`, `collect_own_qml_uris`), the one
/// section walk both share (#1797, #1800).
///
/// Section headers go through `qt_section` (column zero,
/// case-insensitive, rpm's whole set). Conditional directives
/// are the spec model's exact-case family (`%IF` is no
/// conditional, as in rpm) at any indent: the opener saves
/// the section classes, a sibling arm restores them, and
/// `%endif` merges every arm's ending classes (plus the
/// opener's, when no `%else` arm ran). An unmatched or
/// duplicated branch is rpm-invalid and fails closed: nothing
/// from it on is collected.
///
/// Macro bodies are body text, never section or conditional
/// directives, however header-shaped: the continued body of
/// a `%define`/`%global` (only those two parser directives
/// take a continued body; `%undefine`, `%bcond_with` and
/// `%dnl` continuations swallow nothing in rpm), and a line
/// a multiline macro span opened on an earlier line still
/// covers — but only when that span opened on a
/// `%define`/`%global` line, as a braced
/// `%{define:`/`%{global:` span, or on a continued
/// definition body line, judged by the spec model's
/// `macro_spans` opener; a continuation on a body line
/// carries past the span's closing brace, so the line
/// after `foo}\` is still definition body even when the
/// opener line did not itself continue. A bare
/// multiline span (`%{expand:` on its own line) swallows
/// nothing in rpm: the lines it covers are live spec text, so a
/// `Requires:` there is reported, a `%package` there opens
/// its preamble, a qmldir path there is a `%files` entry
/// and a conditional there is a live conditional, as
/// `rpmspec -q` reads them. A line whose model context is
/// inexact (the exotic span fallback) fails closed the same
/// way. The bound: a conditional line inside a continued
/// `%define` body is body text even when the definition
/// stands in an arm rpm would skip and would therefore read
/// the `%else`/`%endif` as live — the collectors read every
/// arm as declared, so the definition reads as executed.
fn qt_line_states(lines: &[String]) -> Vec<QtLineState> {
    let text: String = lines.concat();
    let document = parse_document(&text);
    // The document's lines are the input's physical lines;
    // anything else is a shape this walk cannot judge, and
    // fails closed rather than guessing a mapping.
    let aligned = document.lines.len() == lines.len();
    let mut states = Vec::with_capacity(lines.len());
    let mut possible = QT_PREAMBLE;
    let mut frames: Vec<QtConditionalFrame> = Vec::new();
    let mut macro_body = false;
    let mut stopped = !aligned;
    // The ends of the definition spans still covering the
    // walk, earliest first: a span opened on a
    // `%define`/`%global` line, a braced definition span, or
    // a span opened on a continued definition body line
    // swallows the lines it covers; a bare span is never
    // entered here, so its lines stay live. Spans arrive
    // sorted by start offset, so one pointer registers each
    // span on its opening line.
    let mut define_span_ends: BinaryHeap<Reverse<usize>> = BinaryHeap::new();
    let mut span_index = 0;
    for (index, line) in lines.iter().enumerate() {
        if stopped {
            states.push(QtLineState {
                kind: QtLineKind::Body,
                possible,
            });
            continue;
        }
        let model_line = &document.lines[index];
        if !model_line.context_exact {
            stopped = true;
            states.push(QtLineState {
                kind: QtLineKind::Body,
                possible,
            });
            continue;
        }
        while define_span_ends
            .peek()
            .is_some_and(|Reverse(end)| *end <= model_line.span.start)
        {
            define_span_ends.pop();
        }
        let body_line = macro_body || !define_span_ends.is_empty();
        // Register the spans opening on this line for the
        // lines they cover. The opener decides: a span on a
        // `%define`/`%global` line, a braced
        // `%{define:`/`%{global:` span, and a span on a
        // definition body line are definition text; any
        // other span is bare and its covered lines stay
        // live. Registration never suppresses the opening
        // line itself.
        let define_line = parse_directive_line(line).is_some_and(|directive| {
            matches!(
                ParserDirectiveKind::classify(directive.token),
                Some(ParserDirectiveKind::Define | ParserDirectiveKind::Global)
            ) && !directive.args.is_empty()
        });
        let next_line_start = document
            .lines
            .get(index + 1)
            .map_or(text.len(), |next| next.span.start);
        while span_index < document.macro_spans.len()
            && document.macro_spans[span_index].span.start < next_line_start
        {
            let span = &document.macro_spans[span_index];
            let braced_define = text[span.span.start..].starts_with("%{define:")
                || text[span.span.start..].starts_with("%{global:");
            if body_line || define_line || braced_define {
                define_span_ends.push(Reverse(span.span.end));
            }
            span_index += 1;
        }
        if body_line {
            // Body text mutates no section state. The body
            // runs while each body line itself continues: a
            // plain continued `%define` body, and a
            // definition span whose closing line continues
            // past the brace, alike. A continuation inside
            // a span that stays open carries only to lines
            // the span already covers, so it opens no body
            // past the closer.
            macro_body = qt_line_continues(line);
            states.push(QtLineState {
                kind: QtLineKind::Body,
                possible,
            });
            continue;
        }
        let mut kind = QtLineKind::Content;
        if let Some(directive) = parse_directive_line(line) {
            if let Some(conditional) = ConditionalKind::classify(directive.token) {
                kind = QtLineKind::Directive;
                if conditional.is_opener() {
                    frames.push(QtConditionalFrame {
                        entry: possible,
                        completed_arms: 0,
                        has_else: false,
                    });
                } else if conditional.is_branch() {
                    match frames.last_mut() {
                        Some(frame) if !frame.has_else => {
                            frame.completed_arms |= possible;
                            possible = frame.entry;
                            frame.has_else = conditional == ConditionalKind::Else;
                        }
                        _ => stopped = true,
                    }
                } else {
                    match frames.pop() {
                        Some(frame) => {
                            possible |= frame.completed_arms;
                            if !frame.has_else {
                                possible |= frame.entry;
                            }
                        }
                        None => stopped = true,
                    }
                }
                if stopped {
                    kind = QtLineKind::Body;
                }
            } else if let Some(section) = qt_section(line) {
                kind = QtLineKind::Directive;
                possible = match section {
                    "package" => QT_PREAMBLE,
                    "files" => QT_FILES,
                    _ => QT_OTHER,
                };
            } else if let Some(parser) = ParserDirectiveKind::classify(directive.token) {
                kind = QtLineKind::Directive;
                if matches!(
                    parser,
                    ParserDirectiveKind::Define | ParserDirectiveKind::Global
                ) && !directive.args.is_empty()
                    && qt_line_continues(line)
                {
                    macro_body = true;
                }
            }
        }
        states.push(QtLineState { kind, possible });
    }
    states
}

/// A tag line carrying one of `names` (case-insensitively) and
/// no number, through the shared spec model. The
/// guards the reference regexes encoded per tag — column-zero
/// anchoring, qualifier shape, whitespace before the colon, a
/// non-empty value — stay at each call site, judged on the
/// typed fields instead of re-derived by a pattern.
fn tag_named<'a>(line: &'a str, names: &[&str]) -> Option<TagLine<'a>> {
    let tag = parse_tag_line(line)?;
    if tag.number != TagNumber::Bare {
        return None;
    }
    names.iter().any(|name| tag.name_is(name)).then_some(tag)
}

static DEPRECATED_GREP_RE: OnceLock<Regex> = OnceLock::new();
/// Matches `egrep`/`fgrep` in command position: at line start, or behind
/// whitespace, a path slash, a quote, `(`, a backtick, a backslash, or one
/// of `;`, `|`, `&` — the shapes a shell command invocation takes. Group 1
/// is the command name. The name must end the token: a following word
/// character, `.` or `-` makes it a longer name (an `egrep-helper` script,
/// an `egrep.foo` file), not the deprecated command. A token behind `-`,
/// `.`, `=` or an identifier character is a name fragment or an assignment
/// value (the findutils `posix-egrep` dialect name, a `foo.egrep` data
/// file, a `my-egrep-helper` script, `FOO=egrep`) and never matches.
fn deprecated_grep_re() -> &'static Regex {
    DEPRECATED_GREP_RE.get_or_init(|| {
        Regex::new(r#"(?:^|[\s/'"`(;&|\\])([ef]grep)(?![\w.-])"#).expect("static regex")
    })
}

static TMPFILES_MACRO_RE: OnceLock<Regex> = OnceLock::new();
fn tmpfiles_macro_re() -> &'static Regex {
    TMPFILES_MACRO_RE.get_or_init(|| {
        Regex::new(
            r"%tmpfiles_create_package\b|%tmpfiles_create\b|%\{tmpfiles_create_package\}|%\{tmpfiles_create\}",
        )
        .expect("static regex")
    })
}

static OBSOLETE_SCRIPTLET_MACRO_RE: OnceLock<Regex> = OnceLock::new();
/// An obsolete desktop/mime/icon-cache scriptlet macro
/// (`%desktop_database_post`, `%mime_database_post`,
/// `%icon_theme_cache_post`, and the `%postun` forms) as a word in a
/// shell line: not after a `#` comment start, and not a `%%`
/// escape. The braced `%{...}` spellings match too.
fn obsolete_scriptlet_macro_re() -> &'static Regex {
    OBSOLETE_SCRIPTLET_MACRO_RE.get_or_init(|| {
        Regex::new(r"^[^#]*?(?:^|[\s;&|!()])(%(?:desktop_database|mime_database|icon_theme_cache)_post(?:un)?|%\{(?:desktop_database|mime_database|icon_theme_cache)_post(?:un)?\})(?![A-Za-z0-9_])")
            .expect("static regex")
    })
}

static DEPSCRIPT_OVERRIDE_RE: OnceLock<Regex> = OnceLock::new();

static PARSE_TIME_CONSTRUCT_RE: OnceLock<Regex> = OnceLock::new();
/// A parse-time construct in a tag value: a shell expansion,
/// a Lua expansion, an explicit expansion, or a file load. The `%`
/// must not be part of a `%%` escape: an even run of `%` stays quiet,
/// an odd run fires, so `%%%(` is a real shell expansion behind one
/// escaped `%`.
fn parse_time_construct_re() -> &'static Regex {
    PARSE_TIME_CONSTRUCT_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^%])(?:%%)*(%\(|%\{lua:|%\{expand:|%\{load:)").expect("static regex")
    })
}

static BUILDROOT_WRITE_RE: OnceLock<Regex> = OnceLock::new();
/// A buildroot-mutating command at command position in `%check`:
/// `compileall`, `%fdupes` / `%{fdupes}`, `sed`, `rm` or `install` as a
/// word, at line start or behind whitespace, a path slash, a quote, a
/// backtick, a backslash, `(`, or one of `;`, `|`, `&`.
fn buildroot_write_re() -> &'static Regex {
    BUILDROOT_WRITE_RE.get_or_init(|| {
        Regex::new(r#"(?:^|[\s/'\"`(;&|\\])(?P<cmd>compileall|%fdupes|%\{fdupes\}|sed|rm|install)(?![A-Za-z0-9_-])"#)
            .expect("static regex")
    })
}

static SED_IN_PLACE_RE: OnceLock<Regex> = OnceLock::new();
/// An in-place flag for `sed`: `-i` (with an optional backup
/// suffix or combined short flags, e.g. `-ni`) or `--in-place` (with an
/// optional `=SUFFIX`), as a whitespace-delimited token.
fn sed_in_place_re() -> &'static Regex {
    SED_IN_PLACE_RE.get_or_init(|| {
        Regex::new(r"(?:^|\s)(?:--in-place(?:=\S*)?|-[A-Za-z]*i[^\s]*)(?:\s|$)")
            .expect("static regex")
    })
}

static RUST_TIER1_EMPTY_TEST_RE: OnceLock<Regex> = OnceLock::new();
/// An `%if` / `%elif` emptiness/definedness test on
/// `%{rust_tier1_arches}`: the quoted-`x` `==` / `!=` form, the
/// quoted `== ""` / `!= ""` form, a `%{defined ...}` /
/// `%{undefined ...}` test, or a direct `%ifdef` / `%ifndef` test.
/// Anything before the test must not cross a `#` comment start.
fn rust_tier1_empty_test_re() -> &'static Regex {
    RUST_TIER1_EMPTY_TEST_RE.get_or_init(|| {
        Regex::new(r#"^\s*(?:%(?:ifdef|ifndef)\s+rust_tier1_arches\b|%(?:if|elif)\b[^#]*?(?:%\{(?:defined|undefined)\s+rust_tier1_arches\}|["']x%\{?\??rust_tier1_arches\}?["']\s*(?:==|!=)\s*["']x["']|["']%\{?\??rust_tier1_arches\}?["']\s*(?:==|!=)\s*["']["']))"#)
            .expect("static regex")
    })
}

static RUST_TIER1_INLINE_FALLBACK_RE: OnceLock<Regex> = OnceLock::new();
/// An inline `%{!?rust_tier1_arches:...}` fallback: expands to
/// the default when the macro is undefined. The `%` must not be part
/// of a `%%` escape.
fn rust_tier1_inline_fallback_re() -> &'static Regex {
    RUST_TIER1_INLINE_FALLBACK_RE
        .get_or_init(|| Regex::new(r"(?:^|[^%])%\{!\?rust_tier1_arches:").expect("static regex"))
}
fn depscript_override_re() -> &'static Regex {
    DEPSCRIPT_OVERRIDE_RE.get_or_init(|| {
        Regex::new(r"(^|\s)%(define|global)\s+__find_(requires|provides)\s").expect("static regex")
    })
}

static DEPGEN_DISABLE_RE: OnceLock<Regex> = OnceLock::new();
fn depgen_disable_re() -> &'static Regex {
    DEPGEN_DISABLE_RE.get_or_init(|| {
        Regex::new(r"(^|\s)%(define|global)\s+_use_internal_dependency_generator\s+0")
            .expect("static regex")
    })
}

static PATCH_FUZZ_OVERRIDE_RE: OnceLock<Regex> = OnceLock::new();
fn patch_fuzz_override_re() -> &'static Regex {
    PATCH_FUZZ_OVERRIDE_RE.get_or_init(|| {
        Regex::new(r"(^|\s)%(define|global)\s+_default_patch_fuzz\s+(\d+)").expect("static regex")
    })
}

static QTSQL_ADDRATABASE_RE: OnceLock<Regex> = OnceLock::new();
/// An `addDatabase` call with a literal driver name: the
/// plain `"QSQLITE"` form and the `QStringLiteral` / `QLatin1String`
/// / `QString` wrapper forms. The match does not require the
/// `QSqlDatabase::` qualifier; no non-Qt `addDatabase` is known in
/// practice. The call must start at a word boundary, so a
/// `myaddDatabase` / `foo_addDatabase` substring does not match.
/// A variable driver stays quiet: it cannot be resolved to a package.
fn qtsql_adddatabase_re() -> &'static Regex {
    QTSQL_ADDRATABASE_RE.get_or_init(|| {
        Regex::new(
            r#"\baddDatabase\s*\(\s*(?:(?:QStringLiteral|QLatin1String|QLatin1StringView|QString|QStringView)\s*\(\s*)?"([A-Za-z][A-Za-z0-9_]*)""#,
        )
        .expect("static regex")
    })
}

static QML_IMPORT_RE: OnceLock<Regex> = OnceLock::new();
/// A QML `import` of a bare module name: `import QtQuick 2.15`
/// or `import org.kde.foo as Foo`. A quoted import (`import "foo.js"`)
/// is a file, not a module, and does not match.
fn qml_import_re() -> &'static Regex {
    QML_IMPORT_RE.get_or_init(|| {
        Regex::new(r"(?m)^\s*import\s+([A-Za-z_][A-Za-z0-9_.]*)").expect("static regex")
    })
}

static QMLDIR_MODULE_RE: OnceLock<Regex> = OnceLock::new();
/// A `qmldir` `module` declaration: the package's own QML
/// module URI, which its own imports need no `Requires:` for.
fn qmldir_module_re() -> &'static Regex {
    QMLDIR_MODULE_RE.get_or_init(|| Regex::new(r"(?m)^\s*module\s+(\S+)").expect("static regex"))
}

static QT6_QMLDIR_FILES_RE: OnceLock<Regex> = OnceLock::new();
/// A `%files` entry under `%{_qt6_qmldir}` (or the `%_qt6_qmldir`,
/// `%{_libdir}/qt6/qml`, literal `/usr/lib/qt6/qml` /
/// `/usr/lib64/qt6/qml` spellings) (#1660, #1690): the capture runs
/// to the end of the path token. Whether it names a directory or a
/// file's parent directory is decided in
/// `qmldir_files_path_to_uri`: the module is the directory holding
/// the `qmldir` file.
fn qt6_qmldir_files_re() -> &'static Regex {
    QT6_QMLDIR_FILES_RE.get_or_init(|| {
        Regex::new(
            r"(?:%{_qt6_qmldir}|%_qt6_qmldir|%{_libdir}/qt6/qml|/usr/lib(?:64)?/qt6/qml)/([A-Za-z0-9_./-]+)",
        )
        .expect("static regex")
    })
}

/// `QSqlDatabase::addDatabase` driver name → the `Requires:` that
/// installs it. Drivers outside this map stay quiet: no
/// package is known for them.
const QTSQL_DRIVER_REQUIRES: &[(&str, &str)] = &[
    ("QSQLITE", "qt6-sql-sqlite"),
    ("QPSQL", "qt6-sql-postgresql"),
    ("QMYSQL", "qt6-sql-mysql"),
    ("QODBC", "qt6-sql-unixODBC"),
];

/// Cap on the source bytes the Qt source walk (#1659, #1660) reads per
/// source package: members and loose files charge their size, and the
/// walk stops when the cap is reached. Content past the cap stays
/// unexamined, so the findings stay quiet rather than half-covering.
const QT_SOURCE_WALK_BUDGET_BYTES: u64 = 1 << 30;

/// Cap on the bytes a C++ raw string's closing delimiter is searched
/// for: an unterminated raw string otherwise scans to the end
/// of the member for every `R"(` in it (quadratic in the member). A
/// raw string longer than the cap is treated as an ordinary string,
/// so its contents are scanned as code.
const QT_RAW_STRING_MAX_BYTES: usize = 1 << 20;

/// Total failed raw-string scan bytes allowed per member:
/// the per-scan cap bounds each search, but a member densely packed
/// with unterminated `R"(` still costs O(occurrences x cap) — after
/// a failed search the stripper only advances to the next quote and
/// scans again. Failed searches in one member therefore share this
/// total; once it is spent, later quotes are treated as ordinary
/// strings. Four failed scans is generous for real code (an
/// unterminated raw string is malformed input) and bounds the total
/// per member to O(member + budget).
const QT_RAW_STRING_TOTAL_BUDGET: usize = 4 * QT_RAW_STRING_MAX_BYTES;

/// Archive nesting the Qt source walk opens: a top-level archive, plus
/// one archive inside it. Deeper nesting stays unexamined.
const QT_SOURCE_WALK_MAX_DEPTH: u8 = 1;

static COMPOP_RE: OnceLock<Regex> = OnceLock::new();
fn compop_re() -> &'static Regex {
    COMPOP_RE.get_or_init(|| Regex::new(r"[<>=]").expect("static regex"))
}

/// Anchored: the reference applies it with `re.match` ("intentionally no
/// whitespace before!").
static SETUP_RE: OnceLock<Regex> = OnceLock::new();
fn setup_re() -> &'static Regex {
    SETUP_RE.get_or_init(|| Regex::new(r"^%setup\b").expect("static regex"))
}

static AUTOSETUP_RE: OnceLock<Regex> = OnceLock::new();
fn autosetup_re() -> &'static Regex {
    AUTOSETUP_RE.get_or_init(|| Regex::new(r"^\s*%autosetup(\s.*|$)").expect("static regex"))
}

static AUTOSETUP_N_RE: OnceLock<Regex> = OnceLock::new();
fn autosetup_n_re() -> &'static Regex {
    AUTOSETUP_N_RE.get_or_init(|| Regex::new(r" -[A-Za-z]*N").expect("static regex"))
}

static AUTOPATCH_RE: OnceLock<Regex> = OnceLock::new();
fn autopatch_re() -> &'static Regex {
    AUTOPATCH_RE.get_or_init(|| Regex::new(r"^\s*%autopatch(?:\s|$)").expect("static regex"))
}

static FILELIST_RE: OnceLock<Regex> = OnceLock::new();
fn filelist_re() -> &'static Regex {
    FILELIST_RE.get_or_init(|| Regex::new(r"\s+-f\s+\S+").expect("static regex"))
}

static PKGNAME_RE: OnceLock<Regex> = OnceLock::new();
fn pkgname_re() -> &'static Regex {
    PKGNAME_RE.get_or_init(|| Regex::new(r"\s+(?:-n\s+)?(\S+)").expect("static regex"))
}

static PYTHON_SETUP_TEST_RE: OnceLock<Regex> = OnceLock::new();
fn python_setup_test_re() -> &'static Regex {
    PYTHON_SETUP_TEST_RE.get_or_init(|| Regex::new(r"^[^#]*(setup.py test)").expect("static regex"))
}

static PYTEST_PLAIN_RE: OnceLock<Regex> = OnceLock::new();
/// A plain `%pytest` (or `%{pytest}`) invocation at command position
/// in a shell line: not `%pytest_arch`, not a `%%` escape, and nothing
/// after a `#` comment start.
fn pytest_plain_re() -> &'static Regex {
    PYTEST_PLAIN_RE.get_or_init(|| {
        Regex::new(r"^[^#]*?(?:^|[\s;&|!()`])(?:%pytest|%\{pytest\})(?![A-Za-z0-9_])")
            .expect("static regex")
    })
}

static PYTEST_ARCH_RE: OnceLock<Regex> = OnceLock::new();
/// A `%pytest_arch` (or `%{pytest_arch}`) invocation, same shape as
/// the plain form.
fn pytest_arch_re() -> &'static Regex {
    PYTEST_ARCH_RE.get_or_init(|| {
        Regex::new(r"^[^#]*?(?:^|[\s;&|!()`])(?:%pytest_arch|%\{pytest_arch\})(?![A-Za-z0-9_])")
            .expect("static regex")
    })
}

static PYTHON_SETUP_INSTALL_RE: OnceLock<Regex> = OnceLock::new();
fn python_setup_install_re() -> &'static Regex {
    PYTHON_SETUP_INSTALL_RE.get_or_init(|| {
        Regex::new(r"^[^#]*(setup.py install|%\{?py(thon)?\d*_install)").expect("static regex")
    })
}

static PYTHON_MODULE_DEF_RE: OnceLock<Regex> = OnceLock::new();
fn python_module_def_re() -> &'static Regex {
    PYTHON_MODULE_DEF_RE.get_or_init(|| {
        Regex::new(r"^[^#]*%{\?!python_module:%define python_module\(\)").expect("static regex")
    })
}

static PYTHON_SITELIB_GLOB_RE: OnceLock<Regex> = OnceLock::new();
fn python_sitelib_glob_re() -> &'static Regex {
    PYTHON_SITELIB_GLOB_RE
        .get_or_init(|| Regex::new(r"^[^#]*%{python_site(lib|arch)}/\*\s*$").expect("static regex"))
}

static SHARED_DIR_GLOB_RE: OnceLock<Regex> = OnceLock::new();
fn shared_dir_glob_re() -> &'static Regex {
    SHARED_DIR_GLOB_RE.get_or_init(|| {
        Regex::new(r"^[^#]*%{_(?:bin|data|doc|include|man)dir}/\*\s*$").expect("static regex")
    })
}

static LICENSE_TOKEN_RE: OnceLock<Regex> = OnceLock::new();
/// spec-cleaner's `re_doclicense` (`rpmregexp.py`): a token carrying
/// `LICENSE`, `LICENCE` or `COPYING`, with an optional path prefix and
/// an optional `*` or `.suffix`, ending at whitespace or end of line.
fn license_token_re() -> &'static Regex {
    LICENSE_TOKEN_RE.get_or_init(|| {
        Regex::new(r"(?i)(\S+)?(LICEN(S|C)E|COPYING)(\*|\.(\*|\S+))?($|\s)").expect("static regex")
    })
}

static FILE_QUALIFIER_RE: OnceLock<Regex> = OnceLock::new();
/// spec-cleaner's `re_file_qualifier` (`rpmregexp.py`): the file
/// qualifiers that apply to every file on a `%files` line.
fn file_qualifier_re() -> &'static Regex {
    FILE_QUALIFIER_RE.get_or_init(|| {
        Regex::new(r"%(attr|caps|config|dir|ghost|lang|missingok|verify)(\s*\(|\s|$)")
            .expect("static regex")
    })
}

/// Non-breaking space (`UNICODE_NBSP`).
const NBSP: char = '\u{a0}';

/// The position of the first `#` that starts a shell comment, or `None`.
///
/// `#` inside single- or double-quoted shell strings does not start a
/// comment, and neither does a `#` glued to a word (`${var#pattern}`,
/// `a#b`): a `#` opens a comment only at the start of a word -- at the
/// line start or after whitespace or a command separator. A backslash
/// escapes the next character unless inside single quotes (shell
/// semantics); the caller still decides whether a `#` candidate counts
/// as a comment start. Fixed behaviour per `#1601`.
fn comment_start_pos(line: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut in_single = false;
    let mut in_double = false;
    let mut pos = 0;
    while pos < bytes.len() {
        let c = bytes[pos];
        if c == b'#' && !in_single && !in_double {
            let at_word_start =
                pos == 0 || matches!(bytes[pos - 1], b' ' | b'\t' | b';' | b'&' | b'|' | b'(');
            if at_word_start {
                return Some(pos);
            }
        }
        if c == b'\\' && !in_single && pos + 1 < bytes.len() {
            pos += 2;
            continue;
        }
        if c == b'\'' && !in_double {
            in_single = !in_single;
        } else if c == b'"' && !in_single {
            in_double = !in_double;
        }
        pos += 1;
    }
    None
}

/// Bare names that are spec syntax rather than macros: section
/// headers, `%files` directives and conditional keywords, plus the
/// parser's `%include`. A comment naming one (`# %license is how the
/// license file is shipped`) mentions no macro and stays quiet.
const SPEC_SYNTAX_KEYWORDS: &[&str] = &[
    // Section headers.
    "package",
    "description",
    "changelog",
    "prep",
    "build",
    "install",
    "check",
    "files",
    "clean",
    "pre",
    "post",
    "preun",
    "postun",
    "pretrans",
    "posttrans",
    "verifyscript",
    "trigger",
    "triggerin",
    "triggerprein",
    "triggerun",
    "triggerpostun",
    "filetriggerin",
    "filetrigger",
    "filetriggerun",
    "filetriggerpostun",
    "transfiletriggerin",
    "transfiletrigger",
    "transfiletriggerun",
    "transfiletriggerpostun",
    "generate_buildrequires",
    // `%files` directives.
    "attr",
    "caps",
    "defattr",
    "dir",
    "doc",
    "docdir",
    "license",
    "config",
    "exclude",
    "ghost",
    "lang",
    "missingok",
    "verify",
    "artifact",
    // Conditional keywords and the parser's `%include`.
    "if",
    "ifarch",
    "ifnarch",
    "ifos",
    "ifnos",
    "ifdef",
    "ifndef",
    "ifexpr",
    "else",
    "elif",
    "elifarch",
    "elifnarch",
    "elifos",
    "elifnos",
    "endif",
    "include",
];

/// The macro mentions in a spec comment that `macro-in-comment`
/// reports: every unescaped reference, plain (`%name`, `%{name}`,
/// `%{?name}`) or effectful. The effectful forms are the expansions
/// rpm performs while parsing: shell expansion (`%(...)`), Lua
/// (`%{lua:...}`), macro-file loading (`%{load:...}`) and the executing
/// directives, bare (`%define`, `%global`, `%undefine`, `%lua`,
/// `%load`) and braced (`%{define:...}`, `%{global:...}`,
/// `%{undefine:...}`, `%{error:...}`). Returns the source span of each
/// live occurrence.
///
/// Verified against rpm 4.20.1 (`rpmspec -P` over crafted specs): all
/// of the effectful forms execute, define, load or abort from inside a
/// comment, at parse time in the preamble and at build-script
/// generation in scriptlets, and plain references expand there too —
/// rpm expands macros on a comment line before treating it as a
/// comment, so an expansion that runs to several lines leaves only
/// its first line commented and the tail becomes live spec text or
/// shell. `%[...]` / `%{expr:...}` / `%{getenv:...}` evaluate pure
/// expressions, `%{shell:...}` and `%{eval:...}` do not exist, and
/// conditional keywords in comments are never honoured.
///
/// Whether a `%` run is live follows rpm's expansion passes: the text
/// is expanded once, plus once more per enclosing `%{expand:...}`. On
/// each pass an odd run before an introducer expands (and executes)
/// while an even run collapses to half its length, so `%%(` stays inert
/// but `%%(` inside one `%{expand:...}` executes. Other braced
/// constructs expand their argument in place (even `%{quote:...}`), so
/// their contents are scanned with the surrounding pass budget. A
/// conditional-with-text branch's text expands only when the branch is
/// taken: on rpm 4.20.1 the `%{error:...}`, `%{lua:...}` and `%(...)`
/// forms nested in `%{?name:...}` execute when the guard macro is
/// defined and never when it is not (likewise for a nested untaken
/// branch inside a taken one). Taken-ness turns on the macro state at
/// that point of the parse, which the scan does not decide, so
/// effectful forms in the text are reported, while plain mentions in
/// the text stay quiet. A `%{lua:...}` body reaches the
/// interpreter unexpanded, so it is opaque: the construct itself is the
/// finding and its body is not scanned.
fn comment_macro_mentions(comment: &str) -> Vec<&str> {
    let mut found = Vec::new();
    scan_comment_text(comment, 0, 0, false, &mut found);
    found
}

/// Whether a run of `run` percent signs before an expansion introducer
/// expands within `passes` expansion passes (see `comment_macro_mentions`).
fn percent_run_expands(mut run: usize, passes: usize) -> bool {
    for _ in 0..passes {
        if run % 2 == 1 {
            return true;
        }
        run /= 2;
        if run == 0 {
            return false;
        }
    }
    false
}

/// The end of the first argument token of a bare directive whose name
/// ends at `name_end`, or `None` when no argument follows. A bare
/// directive needs whitespace and an argument to act: `%define` defines
/// the macro named by that argument, `%load` loads the file it names,
/// and so on; a bare name with nothing after it does nothing.
fn bare_directive_argument(text: &str, name_end: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    if !matches!(bytes.get(name_end), Some(b' ' | b'\t')) {
        return None;
    }
    let mut i = name_end;
    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t') {
        i += 1;
    }
    if i == bytes.len() {
        return None;
    }
    while i < bytes.len() && !matches!(bytes[i], b' ' | b'\t') {
        i += 1;
    }
    Some(i)
}

/// The index just past the `close` matching the `open` at `start`,
/// counting nested pairs the way rpm's macro grabber does, or `None`
/// when the span never closes.
fn balanced_span_end(bytes: &[u8], start: usize, open: u8, close: u8) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = start;
    while i < bytes.len() {
        if bytes[i] == open {
            depth += 1;
        } else if bytes[i] == close {
            depth -= 1;
            if depth == 0 {
                return Some(i + 1);
            }
        }
        i += 1;
    }
    None
}

/// Scan `text` (a comment, or the argument of a braced construct) for
/// macro mentions. `expand_depth` counts the enclosing live
/// `%{expand:...}` arguments; `depth` caps construct recursion;
/// `plain_suppressed` holds inside a conditional-with-text form,
/// whose own text is quiet for plain mentions.
fn scan_comment_text<'a>(
    text: &'a str,
    expand_depth: usize,
    depth: usize,
    plain_suppressed: bool,
    found: &mut Vec<&'a str>,
) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'%' {
            i += 1;
            continue;
        }
        let run_start = i;
        while i < bytes.len() && bytes[i] == b'%' {
            i += 1;
        }
        let run = i - run_start;
        match bytes.get(i) {
            Some(b'(') => {
                if percent_run_expands(run, 1 + expand_depth) {
                    let end = balanced_span_end(bytes, i, b'(', b')').unwrap_or(bytes.len());
                    found.push(&text[run_start..end]);
                    i = end;
                }
                // An inert `%(` is literal text: scanning continues
                // into the parentheses as ordinary comment text.
            }
            Some(b'{') => {
                i = scan_braced_construct(
                    text,
                    run_start,
                    i,
                    expand_depth,
                    depth,
                    plain_suppressed,
                    found,
                );
            }
            Some(b'[') => {
                // `%[...]`: a pure expression, but it is expanded in
                // place, so its contents keep the surrounding budget.
                let end = balanced_span_end(bytes, i, b'[', b']');
                if depth < 32 {
                    let inner_end = end.map(|e| e - 1).unwrap_or(bytes.len());
                    scan_comment_text(
                        &text[i + 1..inner_end],
                        expand_depth,
                        depth + 1,
                        plain_suppressed,
                        found,
                    );
                }
                i = end.unwrap_or(bytes.len());
            }
            _ => {
                // A bare directive rpm executes while parsing —
                // `%define` / `%global` / `%undefine` / `%lua` / `%load` —
                // is effectful. Any other name that is not spec syntax
                // (see `SPEC_SYNTAX_KEYWORDS`) is a plain macro
                // reference; a stray `%` has no name at all. A bare
                // conditional reference (`%?name`, `%!name`) carries
                // its sigil before the name: the sigil is consumed so
                // the name is judged exactly as the braced form's is.
                // A sigil'd name never executes, so the directive
                // branch below requires that no sigil was present.
                let sigil = matches!(bytes.get(i), Some(b'?' | b'!'));
                if sigil {
                    i += 1;
                }
                let name_start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let name = &text[name_start..i];
                if !name.is_empty()
                    && !matches!(name, "define" | "global" | "undefine" | "lua" | "load")
                    && !SPEC_SYNTAX_KEYWORDS.contains(&name)
                    && !plain_suppressed
                    && percent_run_expands(run, 1 + expand_depth)
                {
                    // A plain macro reference: rpm expands it on the
                    // comment line, so the mention itself is reported.
                    found.push(&text[run_start..i]);
                }
                if matches!(name, "define" | "global" | "undefine" | "lua" | "load")
                    && !sigil
                    && percent_run_expands(run, 1 + expand_depth)
                    && let Some(arg_end) = bare_directive_argument(text, i)
                {
                    if matches!(name, "define" | "global" | "lua") {
                        // The argument is the rest of the text: a macro
                        // body (stored unexpanded) or Lua code (run
                        // as-is), so it is opaque — the directive itself
                        // is the finding and its body is not scanned.
                        let end = text.trim_end().len();
                        found.push(&text[run_start..end]);
                        i = bytes.len();
                    } else {
                        // `%undefine` / `%load` take a single argument;
                        // text after it keeps the surrounding budget.
                        found.push(&text[run_start..arg_end]);
                        i = arg_end;
                    }
                }
            }
        }
    }
}

/// Handle the `%{` construct whose percent run starts at `run_start`
/// and whose `{` is at `brace`. Returns the index scanning continues
/// from.
fn scan_braced_construct<'a>(
    text: &'a str,
    run_start: usize,
    brace: usize,
    expand_depth: usize,
    depth: usize,
    plain_suppressed: bool,
    found: &mut Vec<&'a str>,
) -> usize {
    let bytes = text.as_bytes();
    // The name: word characters plus the `?`/`!` conditional markers.
    let mut name_end = brace + 1;
    while name_end < bytes.len()
        && (bytes[name_end].is_ascii_alphanumeric()
            || matches!(bytes[name_end], b'_' | b'?' | b'!'))
    {
        name_end += 1;
    }
    let end = balanced_span_end(bytes, brace, b'{', b'}');
    let span_end = end.unwrap_or(bytes.len());
    match bytes.get(name_end) {
        // No argument: a plain (possibly conditional) reference — a
        // mention, reported when its percent run is live.
        Some(b'}') => {
            // The same tests the bare path applies: conditional
            // sigils are stripped before the name is judged, spec
            // syntax is not a macro mention, an executing directive
            // with no argument does nothing, and a lone sigil (the
            // preamble tokenizer's literal empty group) names no
            // macro at all.
            let name = text[brace + 1..name_end].trim_start_matches(['?', '!']);
            if !name.is_empty()
                && !SPEC_SYNTAX_KEYWORDS.contains(&name)
                && !matches!(
                    name,
                    "define" | "global" | "undefine" | "lua" | "load" | "error"
                )
                && !plain_suppressed
                && percent_run_expands(brace - run_start, 1 + expand_depth)
            {
                found.push(&text[run_start..span_end]);
            }
            span_end
        }
        Some(b':' | b' ' | b'\t') => {
            let name = &text[brace + 1..name_end];
            let live = percent_run_expands(brace - run_start, 1 + expand_depth);
            let inner_end = end.map(|e| e - 1).unwrap_or(bytes.len());
            let inner = &text[name_end + 1..inner_end];
            if live
                && matches!(
                    name,
                    "lua" | "load" | "define" | "global" | "undefine" | "error"
                )
                && !inner.trim().is_empty()
            {
                found.push(&text[run_start..span_end]);
            } else if depth < 32 {
                // A live `%{expand:...}` re-expands its argument, adding
                // a pass; everything else (including a dead expansion
                // form, whose argument stays ordinary text) is scanned
                // with the surrounding budget. A conditional-with-text
                // form (`%{?name:text}`) is itself quiet, and so are
                // plain mentions in its text; effectful expansions
                // there still count, because rpm expands them whenever
                // the branch is taken and taken-ness is not decidable
                // from the comment (see `comment_macro_mentions`).
                let extra = if live && name == "expand" {
                    expand_depth + 1
                } else {
                    expand_depth
                };
                let conditional = name.starts_with('?') || name.starts_with('!');
                scan_comment_text(
                    inner,
                    extra,
                    depth + 1,
                    plain_suppressed || conditional,
                    found,
                );
            }
            span_end
        }
        // Not a readable construct: the `{` is literal text.
        _ => brace + 1,
    }
}

/// `line[:-1]`: drop the last character (the line's trailing newline).
fn without_newline(line: &str) -> &str {
    match line.char_indices().next_back() {
        Some((i, _)) => &line[..i],
        None => line,
    }
}

/// `contains_buildroot` (`SpecCheck.py:108-116`): true when the line uses
/// `$RPM_BUILD_ROOT` / `%{buildroot}` without an odd count of escaping
/// `%`s or an even count of escaping backslashes.
fn contains_buildroot(line: &str, re: &Regex) -> bool {
    if let Ok(Some(caps)) = re.captures(line) {
        let backslashes = caps.get(1).map(|m| m.as_str());
        let percents = caps.get(2).map(|m| m.as_str());
        backslashes.is_none_or(|s| s.len() % 2 == 0) && percents.is_none_or(|s| s.len() % 2 != 0)
    } else {
        false
    }
}

/// True when every buildroot reference on the line leads the value of an
/// assignment: a `name=` pair (`DESTDIR=`, `destdir=`, any variable or
/// macro-definition payload name) or a configure-style `--name` option in
/// its `=` or space-separated form. In %build and %prep the buildroot is
/// the install destination, and a reference in that position hands it to
/// the build system as a path parameter the build consumes; a reference
/// in any other position (a command's path or plain argument, a value
/// the reference does not lead, text a compiler flag carries) is not the
/// assignment idiom. Only the text before the first `#` is walked --
/// `RPM_BUILDROOT_RE` cannot see past one, so neither can this. Tokens
/// failing the `contains_buildroot` escaping-parity rule are literals,
/// not references, and are skipped.
fn buildroot_refs_are_install_assignments(line: &str) -> bool {
    let segment = line.split('#').next().unwrap_or("");
    let mut any = false;
    for caps in buildroot_token_re()
        .captures_iter(segment)
        .filter_map(|r| r.ok())
    {
        let backslashes = caps.get(1).map(|m| m.as_str());
        let percents = caps.get(2).map(|m| m.as_str());
        let effective = backslashes.is_none_or(|s| s.len() % 2 == 0)
            && percents.is_none_or(|s| s.len() % 2 != 0);
        if !effective {
            continue;
        }
        any = true;
        let token = caps.get(0).expect("token match");
        let prefix = segment[..token.start()].trim_end_matches(['"', '\'']);
        if !buildroot_assign_eq_re().is_match(prefix).unwrap_or(false)
            && !buildroot_assign_space_re()
                .is_match(prefix)
                .unwrap_or(false)
        {
            return false;
        }
    }
    any
}

/// Per-`%files`-section state for the licence-marking scan,
/// collected line by line and judged once the whole spec has been
/// walked (`flush_license_marking`).
#[derive(Default)]
struct FilesSectionScan {
    /// The header carried `-f`: part of the entry text lives in a list
    /// file the scan cannot see.
    from_list_file: bool,
    /// A generator macro line, braced or unbraced, generates entries
    /// the text scan cannot see.
    has_generator_macro: bool,
    /// The section carries a `%license` line.
    has_license_line: bool,
    /// A `%doc` line (qualified or not) carries a licence token.
    doc_license: bool,
    /// The first licence token on an unqualified `%doc` line, with its
    /// line number: the `license-file-as-doc` candidate.
    doc_license_unqualified: Option<(String, u32)>,
    /// An entry token's basename is a licence token: the licence file
    /// is shipped, unmarked.
    plain_license_entry: bool,
    /// Count of explicit entries: glob-free entries that name a
    /// dotted file or sit in an exec location.
    explicit_entries: u32,
    /// Count of explicit entries that are documentation: `%doc`-line
    /// entries and entries under a documentation directory.
    explicit_doc_entries: u32,
    /// The section lists a build-metadata directory entry
    /// (`*.dist-info`, `*.egg-info`), or a file under one: the
    /// build system assembles the installed tree, licence files
    /// included.
    has_info_entry: bool,
    /// A `%doc` entry whose contents the spec text does not name:
    /// a directory argument, or a glob whose literal prefix reaches
    /// no licence stem. What `%install` left in the directory, or
    /// among the glob's matches, may be a licence file (#831, #832).
    has_indeterminate_doc: bool,
}

/// The `%files` entry directives that lead a line, by the shape their
/// tokens take for the licence-marking scan.
enum FilesDirective {
    /// `%attr`/`%caps`/`%config`/`%lang`/`%missingok`/`%verify`:
    /// the remaining tokens are shipped entries.
    Entry,
    /// `%dir`: the remaining tokens are directories.
    Dir,
    /// `%ghost`: the remaining tokens carry no shipped content.
    Ghost,
}

/// Classify a `%files` line's leading directive token for the
/// licence-marking scan; `None` for entry lines and for directives
/// whose lines carry no judgeable entries (`%docdir`, `%defattr`,
/// `%exclude`, conditionals).
fn files_directive(first: &str) -> Option<FilesDirective> {
    let name: String = first
        .strip_prefix('%')?
        .chars()
        .take_while(|c| c.is_ascii_alphabetic())
        .collect();
    match name.as_str() {
        "attr" | "caps" | "config" | "lang" | "missingok" | "verify" => Some(FilesDirective::Entry),
        "dir" => Some(FilesDirective::Dir),
        "ghost" => Some(FilesDirective::Ghost),
        _ => None,
    }
}

/// A token that consists solely of braced macro invocations,
/// nested (`%{expand:%{...}}`) or concatenated (`%{...}%{...}`):
/// in a `%files` body it generates entries the text scan cannot
/// see. A token carrying any literal text - a macro-composed path
/// such as `%{_bindir}/%{name}` - is an entry, not a generator.
fn is_bare_macro(token: &str) -> bool {
    let bytes = token.as_bytes();
    let mut at = 0;
    let mut spans = 0;
    while at < bytes.len() {
        if !token[at..].starts_with("%{") {
            return false;
        }
        // Find the brace matching the span's opening brace.
        let mut depth = 0;
        let mut end = None;
        for (i, &b) in bytes.iter().enumerate().skip(at + 1) {
            match b {
                b'{' => depth += 1,
                b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(i);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(end) = end else { return false };
        spans += 1;
        at = end + 1;
    }
    spans > 0
}

/// Presence test for the licence-marking scan: the name carries a
/// licence stem (`LICENCE`, `LICENSE`, `COPYING`, `COPYRIGHT`, `GPL`,
/// `LGPL`, `AGPL`) delimited by non-alphanumerics, so `LICENSE_GPL`,
/// `licence-LGPL.txt`, `gpl-2.0.txt`, `COPYING3` and `{COPYING,README}`
/// all count, while a stem buried in a longer word (`LICENSES`,
/// `gplv3`) does not. `COPYING` closed by a digit run counts
/// (`COPYING3`, `COPYING3.LIB`): the digits are the licence version
/// glued to the GNU licence file's name, and the run closes on a
/// non-alphanumeric boundary or the end of the name, where a letter
/// glued to the digits would make a longer word.
/// Every shape `license_token_re` accepts counts too — a stem joined
/// to a prefix (`FOOCOPYING`) is the conversion predicate's shape, so
/// a name the warning fires on always establishes presence.
fn name_carries_licence(name: &str) -> bool {
    if license_token_re().find(name).ok().flatten().is_some() {
        return true;
    }
    let lower = name.to_lowercase();
    let bytes = lower.as_bytes();
    for stem in [
        "licence",
        "license",
        "copying",
        "copyright",
        "agpl",
        "lgpl",
        "gpl",
    ] {
        let mut at = 0;
        while let Some(pos) = lower[at..].find(stem) {
            let start = at + pos;
            let end = start + stem.len();
            let before_ok = start == 0 || !bytes[start - 1].is_ascii_alphanumeric();
            let after_ok = end == bytes.len() || !bytes[end].is_ascii_alphanumeric();
            // `COPYING` closed by a digit run (`COPYING3`,
            // `COPYING3.LIB`) carries the stem with the licence
            // version glued on: the digit run closes on a
            // non-alphanumeric boundary or at the end of the name,
            // where a letter glued to the digits (`COPYING3X`)
            // would make a longer word.
            let digit_suffix = stem == "copying" && {
                let digits = bytes[end..]
                    .iter()
                    .take_while(|b| b.is_ascii_digit())
                    .count();
                digits > 0
                    && (end + digits == bytes.len() || !bytes[end + digits].is_ascii_alphanumeric())
            };
            if before_ok && (after_ok || digit_suffix) {
                return true;
            }
            at = start + 1;
        }
    }
    false
}

/// The digit run glued to a `COPYING` stem in an uppercased glob
/// prefix, with the byte that closes it (`None` at the end of the
/// prefix); `None` when the prefix carries no `COPYING` stem.
/// The digits are the licence version glued to the GNU licence
/// file's name, the shape the plain name test accepts for
/// `COPYING3` and `COPYING3.LIB`.
fn copying_digit_run(upper: &str) -> Option<(usize, Option<u8>)> {
    let rest = upper.strip_prefix("COPYING")?;
    let digits = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    Some((digits, rest.as_bytes().get(digits).copied()))
}

/// A globbed name whose literal prefix reaches into a licence stem
/// (`COPY*`, `LICEN*`, `LICENSE-*`): the glob ships the licence file
/// among its matches. A `COPYING` prefix closed by a digit run
/// counts too (`COPYING3*`), mirroring the plain name test.
fn glob_prefix_carries_licence(basename: &str) -> bool {
    if !basename.contains(['*', '?', '[']) {
        return false;
    }
    let prefix: String = basename
        .chars()
        .take_while(|c| !matches!(c, '*' | '?' | '['))
        .collect();
    if prefix.len() < 3 {
        return false;
    }
    let upper = prefix.to_uppercase();
    ["COPYING", "LICENCE", "LICENSE", "COPYRIGHT"]
        .iter()
        .any(|stem| {
            // The literal prefix is a stem prefix (`COPY*`, `LICEN*`),
            // the whole stem (`COPYING*`), or the stem closed by a
            // non-alphanumeric boundary (`LICENSE-*`, `COPYING.txt*`).
            // A stem running into a longer word (`COPYINGFOO*`) is the
            // buried-stem shape the plain name test rejects.
            stem.starts_with(upper.as_str())
                || upper == *stem
                || (upper.starts_with(stem)
                    && !upper.as_bytes()[stem.len()].is_ascii_alphanumeric())
                || (*stem == "COPYING"
                    && copying_digit_run(&upper).is_some_and(|(digits, next)| {
                        digits > 0 && next.is_none_or(|b| !b.is_ascii_alphanumeric())
                    }))
        })
}

/// A globbed name whose literal prefix runs a licence stem into a
/// longer word (`COPYINGFOO*`): the prefix itself shows the stem
/// buried, the shape the plain name test rejects, so the glob's
/// matches are judged on the names they can carry rather than
/// treated as unknowable. A digit continuation does not bury the
/// stem: `COPYING3*` still runs into the digit-suffixed licence
/// name the plain test accepts. A digit run running into a letter
/// (`COPYING3X*`) is the longer word again, exactly as the plain
/// test rejects `COPYING3X`.
fn glob_prefix_buries_licence_stem(basename: &str) -> bool {
    if !basename.contains(['*', '?', '[']) {
        return false;
    }
    let prefix: String = basename
        .chars()
        .take_while(|c| !matches!(c, '*' | '?' | '['))
        .collect();
    let upper = prefix.to_uppercase();
    ["COPYING", "LICENCE", "LICENSE", "COPYRIGHT"]
        .iter()
        .any(|stem| {
            upper.len() > stem.len()
                && upper.starts_with(stem)
                && (upper.as_bytes()[stem.len()].is_ascii_alphabetic()
                    || (*stem == "COPYING"
                        && copying_digit_run(&upper).is_some_and(|(digits, next)| {
                            digits > 0 && next.is_some_and(|b| b.is_ascii_alphabetic())
                        })))
        })
}

/// The normalised docdir destinations of the licence copies literal
/// `install`/`cp` commands on this `%install` line perform:
/// each destination path as written, with any buildroot prefix and
/// trailing slash removed. A command qualifies at command position
/// (the start of the line or of a `;`/`&&`/`||`/`|` segment, after
/// any environment assignments), spelled `install`, `cp`,
/// `%{__install}` or `%{__cp}` -- an absolute tool path qualifies by
/// its basename. Quoted tokens are unquoted, and a redirection and
/// its target are not arguments. Flags are skipped: the value-taking
/// flags (`-m`, `-o`, `-g`, `--mode`, `--owner`, `--group`) consume
/// the following token or the rest of their bundle, while
/// `-t`/`--target-directory` names the destination itself, so with
/// no target directory the destination is the final positional
/// argument and every earlier positional argument is a source. The
/// copy qualifies when a source's basename carries a licence stem
/// (`name_carries_licence`) or is a glob whose prefix does
/// (`glob_prefix_carries_licence`), and the destination names the
/// docdir or a path under it (`docdir_destination`). An
/// `install -d` line creates directories and copies nothing, so it
/// never qualifies.
fn install_copy_docdirs(line: &str) -> Vec<String> {
    let line = match comment_start_pos(line) {
        Some(pos) => &line[..pos],
        None => line,
    };
    line.split(';')
        .flat_map(|segment| segment.split("&&"))
        .flat_map(|segment| segment.split("||"))
        .flat_map(|segment| segment.split('|'))
        .filter_map(segment_copy_docdir)
        .collect()
}

/// The normalised docdir destination of the copy a single command
/// segment performs; see `install_copy_docdirs`.
fn segment_copy_docdir(segment: &str) -> Option<String> {
    let tokens: Vec<&str> = segment.split_whitespace().map(strip_token_quotes).collect();
    // Environment assignments precede the command proper.
    let start = tokens
        .iter()
        .position(|t| !is_env_assignment(t))
        .unwrap_or(tokens.len());
    let command = *tokens.get(start)?;
    let base = command.rsplit('/').next().unwrap_or(command);
    let is_install = base == "install" || command == "%{__install}";
    if !is_install && base != "cp" && command != "%{__cp}" {
        return None;
    }
    let args = &tokens[start + 1..];
    if is_install && install_creates_dir(args) {
        return None;
    }
    let mut positional: Vec<&str> = Vec::new();
    let mut target_dir: Option<&str> = None;
    let mut options_done = false;
    let mut i = 0;
    while i < args.len() {
        let token = args[i];
        if let Some(skip) = redirect_skip(token) {
            i += skip;
        } else if !options_done && token == "--" {
            options_done = true;
            i += 1;
        } else if !options_done && token.starts_with("--") {
            if token == "--target-directory" {
                target_dir = args.get(i + 1).copied();
                i += 2;
            } else if let Some(value) = token.strip_prefix("--target-directory=") {
                target_dir = Some(value);
                i += 1;
            } else if matches!(token, "--mode" | "--owner" | "--group") {
                i += 2;
            } else {
                i += 1;
            }
        } else if !options_done && token.len() > 1 && token.starts_with('-') {
            // A short-flag bundle: a value-taking letter consumes
            // the rest of the bundle as its value, or the following
            // token when it ends the bundle. The `-t` value is the
            // target directory -- the copy's destination.
            let body = &token[1..];
            match body
                .char_indices()
                .find(|(_, c)| matches!(c, 'm' | 'o' | 'g' | 't'))
            {
                Some((at, kind)) => {
                    let glued = &body[at + kind.len_utf8()..];
                    if kind == 't' {
                        if glued.is_empty() {
                            target_dir = args.get(i + 1).copied();
                            i += 2;
                        } else {
                            target_dir = Some(glued);
                            i += 1;
                        }
                    } else {
                        i += if glued.is_empty() { 2 } else { 1 };
                    }
                }
                None => i += 1,
            }
        } else {
            positional.push(token);
            i += 1;
        }
    }
    let (dest, sources): (&str, &[&str]) = match target_dir {
        Some(dir) => (dir, &positional),
        None => {
            let (dest, sources) = positional.split_last()?;
            (*dest, sources)
        }
    };
    if sources.is_empty() {
        return None;
    }
    let dest = docdir_destination(dest)?;
    sources
        .iter()
        .any(|source| {
            let base = source.rsplit('/').next().unwrap_or(source);
            name_carries_licence(base) || glob_prefix_carries_licence(base)
        })
        .then_some(dest)
}

/// A token with one layer of matching surrounding quotes removed:
/// shell quoting groups a word; it is not part of the word.
fn strip_token_quotes(token: &str) -> &str {
    let bytes = token.as_bytes();
    if token.len() >= 2 {
        let (first, last) = (bytes[0], bytes[token.len() - 1]);
        if (first == b'"' && last == b'"') || (first == b'\'' && last == b'\'') {
            return &token[1..token.len() - 1];
        }
    }
    token
}

/// A leading `NAME=value` environment assignment token: the name is
/// a shell identifier and the value carries no command substitution
/// (a substitution executes, so such a token is no plain assignment).
fn is_env_assignment(token: &str) -> bool {
    let Some((name, value)) = token.split_once('=') else {
        return false;
    };
    !name.is_empty()
        && name
            .bytes()
            .enumerate()
            .all(|(i, b)| b == b'_' || b.is_ascii_alphabetic() || (i > 0 && b.is_ascii_digit()))
        && !value.contains("$(")
        && !value.contains('`')
}

/// The tokens a redirection at this position consumes: the operator
/// plus its target -- one token when the target is glued to the
/// operator (`2>/dev/null`, `>log`), two when it stands alone
/// (`> log`). `None` for a non-redirection token.
fn redirect_skip(token: &str) -> Option<usize> {
    let digits = token.bytes().take_while(|b| b.is_ascii_digit()).count();
    let rest = &token[digits..];
    let rest = rest.strip_prefix('&').unwrap_or(rest);
    if !rest.starts_with('>') && !rest.starts_with('<') {
        return None;
    }
    // `>&` / `<&` are two-character operators too: standalone
    // they take their target as the next word, like `>>` alone.
    let op_len = if rest.starts_with(">>")
        || rest.starts_with("<<")
        || rest.starts_with(">&")
        || rest.starts_with("<&")
    {
        2
    } else {
        1
    };
    Some(if rest.len() > op_len { 1 } else { 2 })
}

/// An `install` argument list creates directories rather than
/// copying when a flag token before the `--` terminator says so
/// (`install_token_creates_dir`): tokens after `--` are operands,
/// never flags.
fn install_creates_dir(args: &[&str]) -> bool {
    args.iter()
        .take_while(|t| **t != "--")
        .any(|t| install_token_creates_dir(t))
}

/// An `install` flag token creates directories rather than copying:
/// `--directory`, or a short-flag bundle whose `d` precedes any
/// value-taking flag (`-dm755` creates; `-gadm` carries a glued
/// group value and copies).
fn install_token_creates_dir(token: &str) -> bool {
    if token == "--directory" {
        return true;
    }
    if !token.starts_with('-') || token.starts_with("--") || token.len() < 2 {
        return false;
    }
    for c in token[1..].chars() {
        if c == 'd' {
            return true;
        }
        if matches!(c, 'm' | 'o' | 'g' | 't') {
            return false;
        }
    }
    false
}

/// The docdir path a copy destination names, as written in the
/// spec: the buildroot prefix and a trailing slash are removed, so
/// the result compares against `%files` entry text. The destination
/// must carry the buildroot prefix (`%{buildroot}`, `%buildroot`,
/// `$RPM_BUILD_ROOT` or `${RPM_BUILD_ROOT}`) -- a bare docdir path
/// names the build host's docdir, not the packaged copy. The
/// destination names the docdir when it is `%{_docdir}`,
/// `%{_defaultdocdir}` or the literal `usr/share/doc`, or a path
/// under any of them; anything else returns `None`.
fn docdir_destination(dest: &str) -> Option<String> {
    let mut rest = dest;
    let mut in_buildroot = false;
    for prefix in [
        "%{buildroot}",
        "%buildroot",
        "${RPM_BUILD_ROOT}",
        "$RPM_BUILD_ROOT",
    ] {
        if let Some(stripped) = rest.strip_prefix(prefix) {
            rest = stripped;
            in_buildroot = true;
            break;
        }
    }
    if !in_buildroot {
        return None;
    }
    let rest = rest.trim_start_matches('/');
    for docdir in ["%{_docdir}", "%{_defaultdocdir}"] {
        if rest == docdir || rest.starts_with(&format!("{docdir}/")) {
            return Some(rest.trim_end_matches('/').to_string());
        }
    }
    // The literal docdir path keeps its leading slash: `%files`
    // entries spell it that way, unlike the macro spellings.
    if rest == "usr/share/doc" || rest.starts_with("usr/share/doc/") {
        return Some(format!("/{}", rest.trim_end_matches('/')));
    }
    None
}

/// An entry path in an executable or library-exec location: its final
/// component names a file even without an extension.
fn in_exec_location(token: &str) -> bool {
    [
        "%{_bindir}/",
        "%{_sbindir}/",
        "%{_libexecdir}/",
        "%{_prefix}/bin/",
        "%{_prefix}/sbin/",
        "%{_prefix}/libexec/",
        "/usr/bin/",
        "/usr/sbin/",
        "/usr/libexec/",
        "/bin/",
        "/sbin/",
    ]
    .iter()
    .any(|prefix| token.starts_with(prefix))
}

/// The entry is documentation: it sits under a documentation
/// directory. `%{_defaultdocdir}` is the canonical documentation
/// directory macro; `%{_docdir}` appears in specs in the wild too.
fn in_doc_location(token: &str) -> bool {
    token.contains("%{_defaultdocdir}") || token.contains("%{_docdir}") || token.contains("/doc/")
}

/// The entry names a build-metadata directory the build system
/// assembles: the dotted metadata suffixes (`*.dist-info`,
/// `*.egg-info`), with a trailing glob marker allowed, or the
/// historical glob spelling `*-info`, whose literal ending
/// names the same directories. Data names ending in `-info`
/// stay ordinary entries.
fn is_info_entry(basename: &str) -> bool {
    let name = basename.strip_suffix('*').unwrap_or(basename);
    name.ends_with(".dist-info") || name.ends_with(".egg-info") || name.ends_with("*-info")
}

/// The value of a `License:` tag line, through the shared
/// spec model; the tag name matches case-insensitively
/// (`rpmspec` accepts `license:` too). A qualified or numbered
/// spelling (`License(fr):`, `License0:`) is not the tag.
fn license_tag_value(line: &str) -> Option<&str> {
    let tag = tag_named(line, &["License"])?;
    tag.qualifier.is_none().then_some(tag.value)
}

/// A `License:` value naming only public-domain dedications: every
/// licence identifier in the SPDX expression is a public-domain
/// identifier, so `MIT AND SUSE-Public-Domain` does not qualify —
/// the expression as a whole is not a dedication. A `LicenseRef-`
/// identifier counts by the identifier it references, so
/// `LicenseRef-SUSE-Public-Domain` qualifies while
/// `LicenseRef-Apache-2.0` does not.
fn license_value_is_public_domain_only(value: &str) -> bool {
    let mut any = false;
    let mut skip_exception = false;
    for token in value.split(|c: char| c.is_whitespace() || matches!(c, '(' | ')' | ',')) {
        let token = token.trim_end_matches('+');
        if token.is_empty() {
            continue;
        }
        if skip_exception {
            skip_exception = false;
            continue;
        }
        if token.eq_ignore_ascii_case("WITH") {
            skip_exception = true;
            continue;
        }
        if ["AND", "OR"]
            .iter()
            .any(|op| token.eq_ignore_ascii_case(op))
        {
            continue;
        }
        any = true;
        // A `LicenseRef-` identifier names the licence it references
        // after the prefix.
        let id = if token.len() > "licenseref-".len()
            && token.as_bytes()[.."licenseref-".len()].eq_ignore_ascii_case(b"licenseref-")
        {
            &token["licenseref-".len()..]
        } else {
            token
        };
        if !["public-domain", "suse-public-domain", "publicdomain"]
            .iter()
            .any(|pd| id.eq_ignore_ascii_case(pd))
        {
            return false;
        }
    }
    any
}

/// The macro name of a token that is exactly one unbraced macro
/// invocation (`%pyproject_files` -> `pyproject_files`); `None` for
/// any other token shape.
fn unbraced_macro_name(token: &str) -> Option<&str> {
    let name = token.strip_prefix('%')?;
    (!name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
        .then_some(name)
}

/// `%files` directive, qualifier and conditional words: a line led
/// by one of these carries entries (or nothing) under rules of its
/// own, so the word never marks its section opaque as a generator
/// macro.
const FILES_DIRECTIVE_WORDS: &[&str] = &[
    "attr",
    "caps",
    "config",
    "defattr",
    "dir",
    "doc",
    "docdir",
    "else",
    "endif",
    "exclude",
    "ghost",
    "if",
    "ifarch",
    "ifnarch",
    "lang",
    "license",
    "missingok",
    "verify",
];

/// The value names a file carrying extension `ext`: the extension
/// is closed by the end of the value or by a character that cannot
/// continue an extension name, so `.gem` does not match inside
/// `.gemspec`.
fn value_names_extension(value: &str, ext: &str) -> bool {
    value.match_indices(ext).any(|(at, _)| {
        value[at + ext.len()..]
            .chars()
            .next()
            .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_')
    })
}

/// The value of a `Source`/`SourceN` tag line, through the
/// shared spec model: bare and digit-numbered only, a
/// macro number (`Source%{n}:`) naming no judged source here.
fn source_tag_value(line: &str) -> Option<&str> {
    let tag = parse_tag_line(line)?;
    if !tag.name_is("Source") || tag.qualifier.is_some() {
        return None;
    }
    match tag.number {
        TagNumber::Bare | TagNumber::Numbered(_) => Some(tag.value),
        TagNumber::Macro => None,
    }
}

/// The line is a `Source`/`SourceN` tag whose value names an archive.
fn source_line_is_archive(line: &str) -> bool {
    let Some(value) = source_tag_value(line) else {
        return false;
    };
    [
        ".tar", ".tgz", ".tbz", ".txz", ".zip", ".jar", ".7z", ".crate", ".gem", ".whl",
    ]
    .iter()
    .any(|ext| value_names_extension(value, ext))
}

/// The line is a `Source`/`SourceN` tag whose value names a package
/// format (gem, wheel) whose installer assembles the whole upstream
/// tree, licence files included.
fn source_line_is_packaged(line: &str) -> bool {
    let Some(value) = source_tag_value(line) else {
        return false;
    };
    value_names_extension(value, ".gem") || value_names_extension(value, ".whl")
}

/// `SpecCheck`, ported from rpmlint's `SpecCheck.py`.
/// One physical line of a shell build section (`%prep`, `%build`,
/// `%install`, `%check`), recorded during the line walk for the
/// deferred exit-status analysis in `flush_check_soundness`.
struct BodyLine {
    section: String,
    instance: u32,
    lineno: u32,
    text: String,
}

/// One enclosing `%if`-family directive in the raw-line walk.
///
/// `construct` identifies the directive instance within the spec (two
/// lines inside the same `%if` block share it); `text` is the
/// whitespace-normalised directive line, so two separate blocks
/// written with the same condition (the `_multibuild` flavour idiom)
/// also compare as the same condition. `segment` is 0 in the `%if`
/// branch, increments per `%elif`, and is `u32::MAX` in the `%else`
/// branch.
#[derive(Clone, Debug)]
struct CondFrame {
    construct: u64,
    text: String,
    segment: u32,
}

/// A conditional construct's full segment domain, recorded by the
/// raw-line walk (`checkline_cond_stack`) for `cond_contexts_cover`:
/// the highest `%elif` segment seen (`segment` 0 is the `%if` branch
/// and increments per `%elif`, so segments `0..=max_segment` all
/// exist), and whether an `%else` branch exists. Keyed by the
/// condition text, the same identity `CondFrame` uses -- two blocks
/// written with the same condition merge their domains, the same
/// approximation as `cond_contexts_compatible`.
#[derive(Clone, Copy, Debug)]
struct CondDomain {
    max_segment: u32,
    has_else: bool,
}

/// Whether two conditional contexts can hold in the same build. The
/// only provable exclusion is a shared condition (the same directive
/// instance, or the same condition text) pinned to different
/// branches: branches of one condition are mutually exclusive.
/// Frames are compared across all levels, not just zipped positions
/// -- a condition nested deeper on one side still excludes the other
/// side's branch of it, since the two contexts can never hold in the
/// same build. Only finding no shared condition in different
/// branches means compatible.
fn cond_contexts_compatible(a: &[CondFrame], b: &[CondFrame]) -> bool {
    for fa in a {
        for fb in b {
            if (fa.construct == fb.construct || fa.text == fb.text) && fa.segment != fb.segment {
                return false;
            }
        }
    }
    true
}

/// Whether the `BuildArch: noarch` declarations jointly cover an
/// invocation context: every build in which the invocation runs is a
/// noarch build. One declaration covers on its own only where each of
/// its conditions is pinned the same way by the invocation; jointly,
/// the declarations must leave no build satisfying the invocation but
/// none of them -- a declaration under one condition does not cover an
/// unconditional invocation, or one under another condition. A
/// condition's domain is its full segment list from the walk's
/// per-condition table (`domains`): segment 0 (the `%if` branch)
/// through the highest `%elif` segment, plus the `%else` branch
/// (segment `u32::MAX`) where one exists, plus "not taken" unless an
/// `%else` exists -- with an else branch some branch always runs,
/// without one the block may simply not run. A branch holding neither
/// a declaration nor an invocation is still modelled: its segment is
/// in the domain even though no frame mentions it, so declarations
/// under two branches of a three-branch condition do not cover an
/// invocation running in the third. Conditions absent from the table
/// (none in practice -- every frame comes from the walk) fall back to
/// the segments mentioned for them.
fn cond_contexts_cover(
    invocation: &[CondFrame],
    decls: &[Vec<CondFrame>],
    domains: &BTreeMap<String, CondDomain>,
) -> bool {
    // Normalise a context to (condition text, segment) pairs; `None`
    // where one condition is pinned to two segments at once -- such
    // a context can never hold.
    fn normalise(ctx: &[CondFrame]) -> Option<Vec<(String, u32)>> {
        let mut out: Vec<(String, u32)> = Vec::new();
        for f in ctx {
            match out.iter().find(|(t, _)| t == &f.text) {
                Some((_, seg)) if *seg != f.segment => return None,
                Some(_) => {}
                None => out.push((f.text.clone(), f.segment)),
            }
        }
        Some(out)
    }
    let Some(inv) = normalise(invocation) else {
        // The invocation can never run.
        return true;
    };
    let decls: Vec<Vec<(String, u32)>> = decls.iter().filter_map(|d| normalise(d)).collect();
    // Fast path: one declaration whose conditions the invocation
    // already pins the same way (an unconditional declaration has no
    // conditions at all).
    if decls.iter().any(|d| {
        d.iter()
            .all(|(t, s)| inv.iter().any(|(it, is)| it == t && is == s))
    }) {
        return true;
    }
    // Distinct conditions across the invocation and the declarations,
    // with their full segment domains: the table's segment list
    // where the walk recorded one, else the mentioned segments.
    let mut conditions: Vec<(String, Vec<u32>, bool)> = Vec::new();
    for (t, s) in inv.iter().chain(decls.iter().flatten()) {
        match conditions.iter_mut().find(|(ct, _, _)| ct == t) {
            Some((_, segs, has_else)) => {
                if !segs.contains(s) {
                    segs.push(*s);
                }
                if *s == u32::MAX {
                    *has_else = true;
                }
            }
            None => {
                let (segs, has_else) = match domains.get(t) {
                    Some(domain) => {
                        let mut segs: Vec<u32> = (0..=domain.max_segment).collect();
                        if domain.has_else {
                            segs.push(u32::MAX);
                        }
                        (segs, domain.has_else)
                    }
                    None => (vec![*s], *s == u32::MAX),
                };
                conditions.push((t.clone(), segs, has_else));
            }
        }
    }
    // Enumerate the builds satisfying the invocation; each must
    // satisfy some declaration.
    fn search(
        conditions: &[(String, Vec<u32>, bool)],
        idx: usize,
        assignment: &mut Vec<(String, Option<u32>)>,
        inv: &[(String, u32)],
        decls: &[Vec<(String, u32)>],
    ) -> bool {
        if idx == conditions.len() {
            let holds = |ctx: &[(String, u32)]| {
                ctx.iter()
                    .all(|(t, s)| assignment.iter().any(|(at, av)| at == t && av == &Some(*s)))
            };
            if !holds(inv) {
                return true;
            }
            return decls.iter().any(|d| holds(d));
        }
        let (text, segs, has_else) = &conditions[idx];
        let mut values: Vec<Option<u32>> = segs.iter().map(|s| Some(*s)).collect();
        if !has_else {
            values.push(None);
        }
        for v in values {
            assignment.push((text.clone(), v));
            let ok = search(conditions, idx + 1, assignment, inv, decls);
            assignment.pop();
            if !ok {
                return false;
            }
        }
        true
    }
    let mut assignment = Vec::new();
    search(&conditions, 0, &mut assignment, &inv, &decls)
}

// `patch-version-macro` / `patch-tag`: the `PATCH-*` tag and
// `%{version}` checks for `Patch:` lines.
//
// The tag vocabulary is the openSUSE convention: `FIX` / `FEATURE`
// × `UPSTREAM` / `OPENSUSE` / `SLE`, plus `NEEDS-REBASE` for
// temporarily-disabled patches. The tag comment sits on the line(s)
// directly above the `Patch:` line: a tag and the file it names sit
// on one line, the reference may sit anywhere in the comment block
// (blank lines and conditionals between the comment and the line do
// not break it), and every UPSTREAM tag naming the file must cite a
// reference (URL, forge link, commit hash, bug id). A comment after
// a `Patch:` line reads as the next patch's tag: the block cannot
// tell a trailing comment from the next patch's tag. The
// version-macro matcher follows rpm's expansion, verified
// against `rpm --eval` with `version` 1.2.3: `%version`,
// `%{version}`, `%{?version}` and `%{version:<anything>}` expand to
// the version (a `:suffix` on a non-parametric macro is an ignored
// argument), while `%{version-foo}`, `%{version.1}` and
// `%{versioned}` are different macros left literal,
// `%{?version:bar}` expands to the branch, and `%%{version}` is an
// escaped literal. A nested `%{version}` inside another macro's
// branch still expands -- even when the outer macro stays literal --
// so the scan descends into every non-plain brace; the only dead
// branch is `%{!?version:...}`, where `version` is always defined.

/// A `PATCH-*` tag: `FIX` / `FEATURE` × `UPSTREAM` / `OPENSUSE` /
/// `SLE`, plus `NEEDS-REBASE` for temporarily-disabled patches.
const PATCH_TAGS: [&str; 7] = [
    "PATCH-FIX-UPSTREAM",
    "PATCH-FIX-OPENSUSE",
    "PATCH-FIX-SLE",
    "PATCH-FEATURE-UPSTREAM",
    "PATCH-FEATURE-OPENSUSE",
    "PATCH-FEATURE-SLE",
    "PATCH-NEEDS-REBASE",
];

fn patch_is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The first `PATCH-*` tag on a line at or after `from`, if any: the
/// tag, whether it is an UPSTREAM tag, and the byte range it spans.
/// A tag must end on a word boundary and must not be the tail of a
/// longer token.
fn find_patch_tag_from(line: &str, from: usize) -> Option<(&'static str, bool, usize, usize)> {
    for (i, _) in line[from..].match_indices("PATCH-") {
        let i = from + i;
        // A tag is not the tail of a longer token (`XPATCH-...`, or
        // a hyphenated prefix like `FOO-PATCH-FIX-UPSTREAM`).
        let left_ok = match line[..i].chars().next_back() {
            None => true,
            Some(c) => !(patch_is_word_char(c) || c == '.' || c == '+' || c == '-' || c == '/'),
        };
        if !left_ok {
            continue;
        }
        for tag in PATCH_TAGS {
            if line[i..].starts_with(tag) {
                let after = i + tag.len();
                // A tag is followed by `:` or whitespace: a `-`
                // continues the tag (`PATCH-FIX-UPSTREAM-FOO` is not
                // `PATCH-FIX-UPSTREAM`).
                let bounded = match line[after..].chars().next() {
                    None => true,
                    Some(':') => true,
                    Some(c) => c.is_whitespace(),
                };
                if bounded {
                    return Some((tag, tag.contains("UPSTREAM"), i, after));
                }
            }
        }
    }
    None
}

/// Every `PATCH-*` tag on a line, in order: the tag, whether it is
/// an UPSTREAM tag, and the byte range it spans. A second tag may
/// follow the first on the same line.
fn find_patch_tags(line: &str) -> Vec<(&'static str, bool, usize, usize)> {
    let mut tags = Vec::new();
    let mut from = 0;
    while let Some((tag, is_upstream, start, after)) = find_patch_tag_from(line, from) {
        tags.push((tag, is_upstream, start, after));
        from = after;
    }
    tags
}

/// Whether the occurrence of a name at byte `i` with length `len`
/// in `text` is a whole token: not part of a longer name, not
/// `name.orig`.
fn patch_tag_is_whole_token(text: &str, i: usize, len: usize) -> bool {
    let before_ok = match text[..i].chars().next_back() {
        None => true,
        Some(c) => !(patch_is_word_char(c) || c == '.' || c == '+' || c == '-'),
    };
    if !before_ok {
        return false;
    }
    let after = &text[i + len..];
    let mut chars = after.chars();
    match chars.next() {
        None => true,
        Some(c) => {
            if patch_is_word_char(c) || c == '+' || c == '-' {
                false
            } else if c == '.' {
                // A `.` followed by a word char extends the name
                // (`fix.patch.orig`); a bare `.` does not.
                !chars.next().map(patch_is_word_char).unwrap_or(false)
            } else {
                true
            }
        }
    }
}

/// Whether `name` occurs in `text` as a whole token: not part of a
/// longer name, not `name.orig`.
fn patch_tag_names_file(text: &str, name: &str) -> bool {
    if name.is_empty() {
        return false;
    }
    text.match_indices(name)
        .any(|(i, _)| patch_tag_is_whole_token(text, i, name.len()))
}

/// `text` with `name` blanked out, but only where it sits as a whole
/// token: a forge path segment named like the patch file
/// (`gh#foo/fix-it.patch#1`) keeps its reference.
fn patch_tag_blank_name(text: &str, name: &str) -> String {
    if name.is_empty() {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find(name) {
        if patch_tag_is_whole_token(rest, i, name.len()) {
            out.push_str(&rest[..i]);
            out.push(' ');
            rest = &rest[i + name.len()..];
        } else {
            out.push_str(&rest[..i + name.len()]);
            rest = &rest[i + name.len()..];
        }
    }
    out.push_str(rest);
    out
}

/// A scheme-less forge link: `github.com/foo/bar/pull/1` and the
/// other known forge hosts, with a path after the host. The host must
/// not be the tail of a longer domain (`notgithub.com`) or a
/// subdomain of one (`foo.github.com`).
fn patch_tag_has_forge_host_reference(text: &str) -> bool {
    const FORGE_HOSTS: [&str; 7] = [
        "github.com",
        "gitlab.com",
        "codeberg.org",
        "invent.kde.org",
        "gitlab.gnome.org",
        "gitlab.freedesktop.org",
        "salsa.debian.org",
    ];
    let lower = text.to_lowercase();
    for host in FORGE_HOSTS {
        let mut start = 0;
        while let Some(i) = lower[start..].find(host) {
            let i = start + i;
            // A `.` before the host is allowed only for the `www.` /
            // `gist.` subdomains: any other dot-prefixed host
            // (`foo.github.com`) is a subdomain, not a forge link.
            let before_ok = match lower[..i].chars().next_back() {
                None => true,
                Some('.') => {
                    let stem = &lower[..i - 1];
                    ["www", "gist"].iter().any(|sub| {
                        stem.ends_with(sub)
                            && stem[..stem.len() - sub.len()]
                                .chars()
                                .next_back()
                                .map(|c| !patch_is_word_char(c))
                                .unwrap_or(true)
                    })
                }
                Some(c) => !(c.is_ascii_alphanumeric() || c == '_' || c == '-' || c == '/'),
            };
            let after = &lower[i + host.len()..];
            if before_ok
                && after.starts_with('/')
                && after[1..]
                    .chars()
                    .next()
                    .map(|c| !c.is_whitespace())
                    .unwrap_or(false)
            {
                return true;
            }
            start = i + host.len();
        }
    }
    false
}

/// A URL reference: `http://` / `https://` plus a non-whitespace
/// character.
fn patch_tag_has_url_reference(text: &str) -> bool {
    let lower = text.to_lowercase();
    for prefix in ["http://", "https://"] {
        for (i, _) in lower.match_indices(prefix) {
            let after = &lower[i + prefix.len()..];
            if let Some(c) = after.chars().next()
                && !c.is_whitespace()
            {
                return true;
            }
        }
    }
    false
}

/// A forge link (`gh#owner/repo#N`, `glgo#group/project!N`) or a bug
/// id (`bsc#N`, `fdo#N`, `GCC#N`): a word starting with a letter,
/// then `#` or `!` and digits, with at least one `/` segment for
/// the forge form. The bug-id form is deliberately broad -- any
/// `word#digits` counts -- so an unknown tracker still cites a
/// reference; a false positive here only silences a warning.
fn patch_tag_has_forge_or_bug_reference(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_ascii_alphabetic() && (i == 0 || !patch_is_word_char(chars[i - 1])) {
            let mut j = i + 1;
            while j < chars.len() && (patch_is_word_char(chars[j]) || chars[j] == '-') {
                j += 1;
            }
            if j < chars.len() && chars[j] == '#' {
                let mut k = j + 1;
                let mut segments = 0;
                let mut final_start = k;
                while k < chars.len() {
                    let start = k;
                    while k < chars.len()
                        && (patch_is_word_char(chars[k]) || chars[k] == '.' || chars[k] == '-')
                    {
                        k += 1;
                    }
                    if k == start || k >= chars.len() || chars[k] != '/' {
                        final_start = start;
                        break;
                    }
                    segments += 1;
                    k += 1;
                }
                if segments > 0 {
                    let end = k;
                    if end > final_start
                        && end < chars.len()
                        && (chars[end] == '#' || chars[end] == '!')
                    {
                        let mut d = end + 1;
                        while d < chars.len() && chars[d].is_ascii_digit() {
                            d += 1;
                        }
                        if d > end + 1 {
                            return true;
                        }
                    }
                }
            }
            let mut j = i + 1;
            while j < chars.len()
                && (chars[j].is_ascii_alphanumeric() || chars[j] == '_' || chars[j] == '-')
            {
                j += 1;
            }
            if j < chars.len() && (chars[j] == '#' || chars[j] == '!') {
                let mut d = j + 1;
                while d < chars.len() && chars[d].is_ascii_digit() {
                    d += 1;
                }
                if d > j + 1 {
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

/// A commit hash: a 7–64 hex run on word boundaries, holding both
/// a digit and a hex letter (a 64-char SHA-256 hash counts). A
/// pure-digit run is a bug number, not a hash. A prose word of hex
/// letters and a digit (`facade1`) reads as a hash; that is accepted,
/// there is no dictionary to tell them apart.
fn patch_tag_has_hex_reference(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if !chars[i].is_ascii_hexdigit() {
            i += 1;
            continue;
        }
        let start = i;
        while i < chars.len() && chars[i].is_ascii_hexdigit() {
            i += 1;
        }
        let run = &chars[start..i];
        let bounded_before = start == 0 || !patch_is_word_char(chars[start - 1]);
        let bounded_after = i >= chars.len() || !patch_is_word_char(chars[i]);
        if bounded_before
            && bounded_after
            && (7..=64).contains(&run.len())
            && run.iter().any(|c| c.is_ascii_digit())
            && run
                .iter()
                .any(|c| c.is_ascii_hexdigit() && !c.is_ascii_digit())
        {
            return true;
        }
    }
    false
}

/// Whether the reference text cites a reference: a URL, a
/// `gh#owner/repo#N` / `glgo#group/project!N` forge link, a bug id
/// (`bsc#N`, `fdo#N`), or a commit hash. URL, forge, and bug
/// references are read off the text as written: blanking a file name
/// out of a forge path segment would destroy the reference
/// (`gh#foo/fix-it.patch#1`). A hash-like file name is no reference,
/// so the file names are blanked out before the hash scan only. The
/// text is the whole comment block above the `Patch:` line.
fn patch_tag_cites_reference(lines: &[&str], names: &std::collections::HashSet<String>) -> bool {
    let text = lines.join("\n");
    if patch_tag_has_url_reference(&text)
        || patch_tag_has_forge_host_reference(&text)
        || patch_tag_has_forge_or_bug_reference(&text)
    {
        return true;
    }
    let mut blanked = text;
    let mut ordered: Vec<&String> = names.iter().collect();
    ordered.sort_by_key(|name| std::cmp::Reverse(name.len()));
    for name in ordered {
        blanked = patch_tag_blank_name(&blanked, name);
    }
    patch_tag_has_hex_reference(&blanked)
}

/// Whether the line defines or undefines a macro: a `%define` /
/// `%global` / `%undefine` between the tag comment and the `Patch:`
/// line does not break the block.
fn patch_is_define_line(line: &str) -> bool {
    let trimmed = line.trim_start();
    ["%define", "%global", "%undefine"].iter().any(|kw| {
        trimmed
            .strip_prefix(kw)
            .map(|rest| rest.is_empty() || rest.starts_with(char::is_whitespace))
            .unwrap_or(false)
    })
}

/// Whether the stripped line is a conditional around a `Patch:` line:
/// an `%if` / `%else` / `%elif` / `%endif` between the patch and its
/// comment.
fn patch_is_conditional_line(line: &str) -> bool {
    let stripped = line.trim();
    stripped.starts_with("%if")
        || stripped.starts_with("%else")
        || stripped.starts_with("%elif")
        || stripped.starts_with("%endif")
}

/// The file a `Source:`/`Patch:` value names: the part after `#/`
/// for a URL, else the last path part.
fn patch_base_name(value: &str) -> &str {
    match value.rfind("#/") {
        Some(idx) => &value[idx + 2..],
        None => value.rsplit('/').next().unwrap_or(value),
    }
}

/// `name` with every version macro replaced by the spec's concrete
/// `Version:` value, so a tag comment naming the file literally
/// (`fix-1.2.3.patch`) matches a `Patch:` value carrying `%{version}`
/// (`fix-%{version}.patch`). `version` is always defined, so the
/// conditional forms follow rpm: `%{?version:...}` takes its branch,
/// `%{!?version:...}` is dead, and any other `:suffix` is an ignored
/// argument (rpm-macros(7): `%{NAME:ARGUMENT}` passes the string as
/// the sole argument). Nested version macros inside another macro's
/// branch are substituted too. Depth is capped at 32, like the
/// expander: a deeper nest is left as written.
fn patch_substitute_version(name: &str, version: &str) -> String {
    patch_substitute_version_depth(name, version, 0)
}

fn patch_substitute_version_depth(name: &str, version: &str, depth: usize) -> String {
    if depth > 32 {
        return name.to_string();
    }
    let chars: Vec<char> = name.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] != '%' {
            out.push(chars[i]);
            i += 1;
            continue;
        }
        // `%%` is an escaped literal: keep it.
        if chars.get(i + 1) == Some(&'%') {
            out.push('%');
            out.push('%');
            i += 2;
            continue;
        }
        if chars.get(i + 1) == Some(&'{') {
            let Some(close) = patch_matching_brace(&chars, i + 1) else {
                out.push('%');
                i += 1;
                continue;
            };
            let inner: String = chars[i + 2..close].iter().collect();
            let (negated, rest) = match inner.strip_prefix('!') {
                Some(rest) => (true, rest),
                None => (false, inner.as_str()),
            };
            let (conditional, rest) = match rest.strip_prefix('?') {
                Some(rest) => (true, rest),
                None => (false, rest),
            };
            let name_len = rest
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'.' || *b == b'-')
                .count();
            let head = &rest[..name_len];
            let after = &rest[name_len..];
            if head == "version" {
                if after.is_empty() {
                    if !(conditional && negated) {
                        out.push_str(version);
                    }
                    i = close + 1;
                    continue;
                }
                if let Some(branch) = after.strip_prefix(':') {
                    if conditional && negated {
                        // `%{!?version:...}`: dead branch.
                    } else if conditional {
                        // `%{?version:...}`: the branch is live.
                        out.push_str(&patch_substitute_version_depth(branch, version, depth + 1));
                    } else {
                        // Ignored argument: the value.
                        out.push_str(version);
                    }
                    i = close + 1;
                    continue;
                }
                // Any other continuation: substitute inside the brace.
                out.push('%');
                out.push('{');
                out.push_str(&patch_substitute_version_depth(&inner, version, depth + 1));
                out.push('}');
                i = close + 1;
                continue;
            }
            // A different macro: substitute inside -- a nested version
            // macro in its branch still expands.
            out.push('%');
            out.push('{');
            out.push_str(&patch_substitute_version_depth(&inner, version, depth + 1));
            out.push('}');
            i = close + 1;
            continue;
        }
        // Unbraced `%name`.
        let mut j = i + 1;
        while j < chars.len() && (chars[j].is_ascii_alphanumeric() || chars[j] == '_') {
            j += 1;
        }
        if j > i + 1 {
            if chars[i + 1..j].iter().collect::<String>() == "version" {
                out.push_str(version);
            } else {
                out.push_str(&chars[i..j].iter().collect::<String>());
            }
            i = j;
        } else {
            out.push('%');
            i += 1;
        }
    }
    out
}

/// One `Patch:` line's tag verdict: what is wrong with its tag, if
/// anything. Every tag on every comment line above the `Patch:` line
/// counts: a tag names the file only if the file sits after it and
/// before the next tag on the line, so two tags for different files
/// may share one line. The reference may sit anywhere in the comment
/// block, and every UPSTREAM tag naming the file must cite one. The
/// `Patch:` value itself is the file being downloaded, not a
/// reference.
fn patch_tag_verdict(
    block: &[String],
    names: &std::collections::HashSet<String>,
    file: &str,
) -> Option<String> {
    let mut tagged = 0usize;
    let mut naming_any = false;
    let mut naming_upstream = false;
    for text in block {
        let tags = find_patch_tags(text);
        for (j, (_, is_upstream, _, after)) in tags.iter().enumerate() {
            tagged += 1;
            let next = tags
                .get(j + 1)
                .map(|&(_, _, start, _)| start)
                .unwrap_or(text.len());
            let segment = &text[*after..next];
            if names.iter().any(|n| patch_tag_names_file(segment, n)) {
                naming_any = true;
                if *is_upstream {
                    naming_upstream = true;
                }
            }
        }
    }
    if tagged == 0 {
        return Some(format!("{file} has no PATCH-* tag in the comment above it"));
    }
    if !naming_any {
        return Some(format!("the PATCH-* tag above {file} does not name it"));
    }
    if naming_upstream {
        let cited: Vec<&str> = block.iter().map(String::as_str).collect();
        if !patch_tag_cites_reference(&cited, names) {
            return Some(format!(
                "the PATCH-*-UPSTREAM tag of {file} cites no reference (URL, gh#owner/repo#N, commit, bug id like bsc#N)"
            ));
        }
    }
    None
}

/// The index of the `}` matching the `%{` whose `{` sits at `open`,
/// with nested `%{...}` pairs counted; `None` when unclosed.
fn patch_matching_brace(chars: &[char], open: usize) -> Option<usize> {
    let mut depth = 1;
    let mut i = open + 1;
    while i < chars.len() {
        if chars[i] == '%' && chars.get(i + 1) == Some(&'{') {
            depth += 1;
            i += 2;
            continue;
        }
        if chars[i] == '}' {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// The single-token `%define`/`%global` value for `name`, last
/// definition wins: the lookup for patch-macro expansion. A
/// multi-token value is no file name, so it never expands here.
fn patch_define<'a>(defines: &'a [(String, String)], name: &str) -> Option<&'a str> {
    defines
        .iter()
        .rev()
        .find(|(n, _)| n == name)
        .map(|(_, v)| v.as_str())
        .filter(|v| !v.is_empty() && v.split_whitespace().count() == 1)
}

/// Whether `name` is defined by a `%define`/`%global` in scope, even
/// when its value is empty or multi-token and so cannot be expanded
/// into a file name: definedness and expandability are separate. A
/// defined-but-unexpandable macro still resolves the conditional
/// tests -- `%{?name:...}` is live, `%{!?name:...}` is dead.
fn patch_defined(defines: &[(String, String)], name: &str) -> bool {
    defines.iter().rev().any(|(n, _)| n == name)
}

/// Keep a macro as written, with its inside expanded: the matcher
/// reads the macro itself, and descends into a branch the build
/// environment may make live.
fn push_kept_macro(out: &mut String, inner: &str, defines: &[(String, String)], depth: usize) {
    out.push('%');
    out.push('{');
    out.push_str(&expand_patch_macros_once_depth(inner, defines, depth + 1));
    out.push('}');
}

/// Keep a defined macro by name only: `%{name:...}` is the defined
/// value with the suffix an ignored argument, so when the value
/// cannot be inlined the suffix must not survive into the expanded
/// text for the matcher to read (#1647 Low 5: a `%{version}` hidden
/// in the suffix is not in the expansion). The `!` is kept: it is
/// part of the name test, not the suffix.
fn push_kept_macro_name(out: &mut String, negated: bool, name: &str) {
    out.push('%');
    out.push('{');
    if negated {
        out.push('!');
    }
    out.push_str(name);
    out.push('}');
}

/// Expand the macros in `value` as far as `defines` allow, except
/// `version` itself: a `%{version}` stays for the matcher to find,
/// the way the gate reads "through a `%define`" -- `%{myver}` where
/// `%define myver %{version}` still reads as a version name. `%%`
/// stays escaped so the matcher sees the escape. Conditional forms
/// follow rpm: `%{?name:...}` expands its branch when `name` is
/// defined, `%{!?name:...}` when it is not, `%{name:...}` is the
/// defined value with the suffix an ignored argument; an unknown
/// macro's conditional is left as written and the matcher descends
/// into it, since the build environment may define it. A defined
/// macro whose value is empty or multi-token cannot be inlined, but
/// it still resolves the conditional tests by definedness alone; in
/// the `%{name:...}` form its ignored suffix is dropped with the
/// value, so no `%{version}` hidden in the suffix leaks into the
/// expansion.
fn expand_patch_macros(value: &str, defines: &[(String, String)]) -> String {
    let mut current = value.to_string();
    // Ten passes, like `sc_expand`: a `%define` chain six deep still
    // resolves. A cycle never fixpoints and simply runs the passes out.
    for _ in 0..10 {
        let next = expand_patch_macros_once(&current, defines);
        if next == current {
            break;
        }
        current = next;
    }
    current
}

fn expand_patch_macros_once(value: &str, defines: &[(String, String)]) -> String {
    expand_patch_macros_once_depth(value, defines, 0)
}

/// One expansion pass, capped at 32 nesting levels: a deeper nest is
/// left as written, and the matcher descends into it fail-closed.
fn expand_patch_macros_once_depth(
    value: &str,
    defines: &[(String, String)],
    depth: usize,
) -> String {
    if depth > 32 {
        return value.to_string();
    }
    let chars: Vec<char> = value.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] != '%' {
            out.push(chars[i]);
            i += 1;
            continue;
        }
        // `%%` is an escaped literal: keep it, so the matcher sees
        // the escape instead of a macro.
        if chars.get(i + 1) == Some(&'%') {
            out.push('%');
            out.push('%');
            i += 2;
            continue;
        }
        if chars.get(i + 1) == Some(&'{') {
            let Some(close) = patch_matching_brace(&chars, i + 1) else {
                out.push('%');
                i += 1;
                continue;
            };
            let inner: String = chars[i + 2..close].iter().collect();
            // The prefix is `!` (negation) and/or `?` (conditional
            // test): `%{!?name:...}` expands its branch when `name` is
            // NOT defined; a bare `!` is dropped.
            let (negated, rest) = match inner.strip_prefix('!') {
                Some(rest) => (true, rest),
                None => (false, inner.as_str()),
            };
            let (conditional, rest) = match rest.strip_prefix('?') {
                Some(rest) => (true, rest),
                None => (false, rest),
            };
            let name_len = rest
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'.' || *b == b'-')
                .count();
            let name = &rest[..name_len];
            let after = &rest[name_len..];
            if name == "version" {
                // Never expand `version` itself: the matcher reads it.
                out.push_str(&chars[i..=close].iter().collect::<String>());
                i = close + 1;
                continue;
            }
            match patch_define(defines, name) {
                Some(expanded) => {
                    if after.is_empty() {
                        // `%{name}`, `%{?name}`, `%{!name}`: the value.
                        // `%{!?name}`: empty, `name` is defined.
                        if !(conditional && negated) {
                            out.push_str(expanded);
                        }
                    } else if let Some(branch) = after.strip_prefix(':') {
                        if conditional && !negated {
                            // `%{?name:...}`: the branch is live.
                            out.push_str(&expand_patch_macros_once_depth(
                                branch,
                                defines,
                                depth + 1,
                            ));
                        } else if conditional && negated {
                            // `%{!?name:...}`: the branch is dead,
                            // `name` is defined.
                        } else {
                            // `%{name:...}` / `%{!name:...}`: the suffix
                            // is an ignored argument, the macro expands
                            // to its value.
                            out.push_str(expanded);
                        }
                    } else {
                        // Any other continuation: keep the macro, with
                        // its inside expanded.
                        push_kept_macro(&mut out, &inner, defines, depth);
                    }
                    i = close + 1;
                }
                None => {
                    if patch_defined(defines, name) {
                        // Defined but unexpandable (empty or multi-token
                        // value): the value cannot be inlined, but the
                        // conditional tests still resolve by definedness.
                        if after.is_empty() {
                            if conditional && negated {
                                // `%{!?name}`: empty, `name` is defined.
                            } else {
                                // `%{?name}` / `%{name}`: keep the macro,
                                // the value cannot be inlined.
                                push_kept_macro(&mut out, &inner, defines, depth);
                            }
                        } else if let Some(branch) = after.strip_prefix(':') {
                            if conditional && !negated {
                                // `%{?name:...}`: the branch is live.
                                out.push_str(&expand_patch_macros_once_depth(
                                    branch,
                                    defines,
                                    depth + 1,
                                ));
                            } else if conditional && negated {
                                // `%{!?name:...}`: the branch is dead.
                            } else {
                                // `%{name:...}`: expands to the value,
                                // which cannot be inlined; the suffix is
                                // an ignored argument, so keep the name
                                // only -- a `%{version}` hidden in the
                                // suffix is not in the expansion.
                                push_kept_macro_name(&mut out, negated, name);
                            }
                        } else {
                            push_kept_macro(&mut out, &inner, defines, depth);
                        }
                    } else if after.is_empty() && conditional && !negated {
                        // `%{?name}` with no definition: empty.
                    } else {
                        // Unknown macro: keep it, with its inside
                        // expanded, so the matcher can descend into a
                        // branch the build environment may make live.
                        push_kept_macro(&mut out, &inner, defines, depth);
                    }
                    i = close + 1;
                }
            }
            continue;
        }
        // Unbraced `%name`.
        let mut j = i + 1;
        while j < chars.len() && (chars[j].is_ascii_alphanumeric() || chars[j] == '_') {
            j += 1;
        }
        if j > i + 1 {
            let name: String = chars[i + 1..j].iter().collect();
            if name == "version" {
                out.push_str(&chars[i..j].iter().collect::<String>());
            } else if let Some(expanded) = patch_define(defines, &name) {
                out.push_str(expanded);
            } else {
                out.push_str(&chars[i..j].iter().collect::<String>());
            }
            i = j;
        } else {
            out.push('%');
            i += 1;
        }
    }
    out
}

/// Whether `name` carries a version macro: `%version`,
/// `%{version}`, `%{?version}`, `%{version:-...}` -- every spelling
/// that expands to the version and so renames the file on a bump.
/// `%{versioned}` is another macro, not this one; `%{version-foo}`
/// and `%{version.1}` are different macros left literal;
/// `%{?version:bar}` expands to the branch; `%%{version}` is an
/// escaped literal. Verified against `rpm --eval` (see the module
/// docs). A nested `%{version}` inside another macro's branch still
/// expands, so the scan descends into every non-plain brace; the
/// only dead branch is `%{!?version:...}`, where `version` is always
/// defined.
fn has_version_macro(name: &str) -> bool {
    let chars: Vec<char> = name.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] != '%' {
            i += 1;
            continue;
        }
        // `%%` is an escaped literal, not a macro.
        if chars.get(i + 1) == Some(&'%') {
            i += 2;
            continue;
        }
        if chars.get(i + 1) == Some(&'{') {
            let Some(close) = patch_matching_brace(&chars, i + 1) else {
                i += 1;
                continue;
            };
            let inner: String = chars[i + 2..close].iter().collect();
            // The prefix is `!` (negation) and/or `?` (conditional
            // test): `%{!?name:...}` expands its branch when `name` is
            // NOT defined; a bare `!` is dropped.
            let (negated, rest) = match inner.strip_prefix('!') {
                Some(rest) => (true, rest),
                None => (false, inner.as_str()),
            };
            let (conditional, rest) = match rest.strip_prefix('?') {
                Some(rest) => (true, rest),
                None => (false, rest),
            };
            let name_len = rest
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'.' || *b == b'-')
                .count();
            let head = &rest[..name_len];
            let after = &rest[name_len..];
            if head == "version" {
                if after.is_empty() {
                    // `%{version}`, `%{?version}`, `%{!version}`: the
                    // value. `%{!?version}`: empty, `version` is always
                    // defined.
                    if !(conditional && negated) {
                        return true;
                    }
                    i = close + 1;
                    continue;
                }
                if after.starts_with(':') {
                    // `%{!?version:...}`: the branch is dead,
                    // `version` is always defined.
                    if conditional && negated {
                        i = close + 1;
                        continue;
                    }
                    // `%{version:...}` / `%{!version:...}`: the suffix
                    // is an ignored argument, the macro expands to the
                    // version.
                    if !conditional {
                        return true;
                    }
                    // `%{?version:...}`: the branch is live, scan it.
                }
                // Any other continuation: scan inside the brace.
                i += 1;
                continue;
            }
            // A different macro: scan inside -- a nested macro in
            // its branch still expands.
            i += 1;
            continue;
        }
        let mut j = i + 1;
        while j < chars.len() && (chars[j].is_ascii_alphanumeric() || chars[j] == '_') {
            j += 1;
        }
        if j > i + 1 && chars[i + 1..j].iter().collect::<String>() == "version" {
            return true;
        }
        i = if j > i + 1 { j } else { i + 1 };
    }
    false
}

pub struct SpecCheck {
    mini_mode: bool,
    /// SUSE flavor selected (`Config::is_suse_flavor`): gates the
    /// identity-tag errors.
    suse_flavor: bool,
    macro_re: Regex,
    applied_patch_rpm420_re: Regex,
    applied_patch_re: Regex,
    applied_patch_p_re: Regex,
    applied_patch_pipe_re: Regex,
    applied_patch_i_re: Regex,
    suse_version_re: Regex,
    sle_version_re: Regex,
    make_check_re: Regex,
    dead_configure_flag_re: Regex,
    rpm_buildroot_re: Regex,
    libdir_re: Regex,
    description_lang_re: Regex,
    deprecated_grep_re: Regex,
    tmpfiles_macro_re: Regex,
    obsolete_scriptlet_macro_re: Regex,
    parse_time_construct_re: Regex,
    buildroot_write_re: Regex,
    sed_in_place_re: Regex,
    rust_tier1_empty_test_re: Regex,
    rust_tier1_inline_fallback_re: Regex,
    /// Required: spec parsing shells out to `rpm`.
    rpm: Tool,
    /// A checked spec actually reached `check_specfile_error`, so
    /// `rpm` was needed (`check-skipped` gate); `Cell` because that
    /// path takes `&self`.
    rpm_needed: std::cell::Cell<bool>,
    depscript_override_re: Regex,
    depgen_disable_re: Regex,
    patch_fuzz_override_re: Regex,
    compop_re: Regex,
    setup_re: Regex,
    autosetup_re: Regex,
    autosetup_n_re: Regex,
    autopatch_re: Regex,
    patch_applying_macros: Vec<String>,
    filelist_re: Regex,
    pkgname_re: Regex,
    python_setup_test_re: Regex,
    pytest_plain_re: Regex,
    pytest_arch_re: Regex,
    python_setup_install_re: Regex,
    python_module_def_re: Regex,
    python_sitelib_glob_re: Regex,
    shared_dir_glob_re: Regex,
    license_token_re: Regex,
    file_qualifier_re: Regex,
    with_macro_empty_re: Regex,
    cmake_kf_re: Regex,
    build_testing_re: Regex,
    // Per-package state (`_default_state`).
    spec_file: Option<String>,
    spec_name: Option<String>,
    patches: BTreeMap<i64, String>,
    /// The `#` comment lines directly above the `Patch:` line being
    /// walked, in order: the block `patch-tag` judges. A section
    /// header or any other non-comment, non-conditional line clears
    /// it; reset per spec.
    patch_comment_block: Vec<String>,
    applied_patches: Vec<i64>,
    patches_auto_applied: bool,
    depscript_override: bool,
    depgen_disabled: bool,
    patch_fuzz_override: bool,
    section: BTreeMap<String, u32>,
    /// Body lines of every `%clean` section, for the
    /// superfluous-`%clean` judgement: a body doing work beyond
    /// removing the buildroot is not superfluous.
    clean_body: Vec<String>,
    declarative: bool,
    current_section: String,
    current_package: Option<String>,
    package_noarch: BTreeMap<Option<String>, Vec<Vec<CondFrame>>>,
    /// #1658: `BuildRequires: gcc-c++` lines (lineno, conditional
    /// context) and `BuildRequires: kf6-extra-cmake-modules`
    /// conditional contexts, for the deferred redundancy check
    /// (`flush_gcc_cxx_kf6`).
    gcc_cxx_brs: Vec<(u32, Vec<CondFrame>)>,
    kf6_ecm_brs: Vec<Vec<CondFrame>>,
    /// Conditional context of the line being walked: one frame per
    /// enclosing `%if`-family directive, outermost first. Maintained
    /// by `checkline_cond_stack` ahead of the other per-line scans.
    cond_stack: Vec<CondFrame>,
    /// Per-condition segment domains for `cond_contexts_cover`,
    /// recorded by `checkline_cond_stack` alongside the frames;
    /// reset per spec.
    cond_domains: BTreeMap<String, CondDomain>,
    /// Id source for `CondFrame::construct`; reset per spec.
    cond_next_construct: u64,
    spec_only: bool,
    license_sections: Vec<FilesSectionScan>,
    license_section: Option<FilesSectionScan>,
    /// The walker is in a preamble region (the main preamble, or a
    /// `%package` preamble): the only regions whose `License:` and
    /// `Source` lines are tags rather than body text.
    license_preamble: bool,
    license_tag_seen: bool,
    /// A `# Copyright` comment line was seen anywhere in the spec
    /// (distinct from the obsolete `Copyright:` tag).
    copyright_comment_seen: bool,
    license_tags_public_domain: bool,
    license_in_install: bool,
    license_install_dests: Vec<String>,
    /// A `%install` line continued with a trailing backslash: the
    /// partial logical line, scanned once its continuation arrives.
    license_install_join: String,
    archive_source_seen: bool,
    packaged_source_seen: bool,
    /// #1019: shell-section lines and whole-spec facts for the
    /// deferred exit-status analysis (`flush_check_soundness`).
    body_lines: Vec<BodyLine>,
    prev_section: String,
    section_instance: u32,
    saw_cmake_kf: bool,
    build_testing_on: bool,
    install_post_nil: bool,
    /// #1650: shell-`if` nesting depth inside `%install` for the
    /// manual-strip scan: a strip on a line the depth covers sits in
    /// a conditional arm.
    strip_if_depth: u32,
    /// #1650/#1669: the here-document delimiters the manual-strip
    /// scan is inside, outermost first: a heredoc body is content,
    /// not a command. A queue, not one delimiter: one line can open
    /// several heredocs (`cat <<A <<B`), whose bodies follow in
    /// order.
    strip_heredocs: Vec<String>,
    /// #1669: a `%install` line continued with a trailing
    /// backslash: the partial logical line, scanned once its
    /// continuation arrives (mirrors `license_install_join`).
    strip_join: String,
    /// #1695: the physical line the pending `strip_join`
    /// started on, and whether any rpm conditional covered
    /// that line: a flushed join fires at its start line,
    /// under the conditional context of its first line --
    /// not the line (or `%if`) that ends it.
    strip_join_start: Option<u32>,
    strip_join_cond_empty: bool,
    /// #1675: open-subshell depth inside `%install` for the
    /// manual-strip scan, carried across lines alongside
    /// `strip_if_depth`: only the `if`/`fi` scoping depends on
    /// it -- an `if`/`fi` at paren depth 0 moves the top-level
    /// depth, one inside open parens moves
    /// `strip_subshell_if_depth` instead, so a subshell `if`
    /// split across lines neither leaks its arm nor lets its
    /// `fi` close an outer `if`. A strip fires unless an `if`
    /// arm covers it at either level, so a strip in a subshell
    /// with no `if` still fires.
    strip_paren_depth: i32,
    /// #1675: `if` depth opened inside an open
    /// subshell inside `%install`, for the manual-strip scan: a
    /// strip stays quiet only while this or `strip_if_depth`
    /// covers it. An `if` inside parens opens this depth, its
    /// `fi` closes it; it resets when the parens close, so an
    /// unclosed subshell `if` cannot quiet later lines.
    strip_subshell_if_depth: u32,
    /// #1675 (follow-up): how deep the manual-strip scan sits in
    /// `case ... in` ... `esac` regions inside `%install`, for the
    /// case-pattern paren accounting below.
    strip_case_depth: u32,
    /// #1675 (follow-up): whether the manual-strip scan is at a
    /// `case` pattern position inside `%install`: the next `)` ends
    /// a pattern instead of closing a subshell, so it must not drain
    /// `strip_paren_depth`.
    strip_case_pat: bool,
    /// #1675: whether the manual-strip scan sits
    /// inside a `case` arm body inside `%install`: a pattern `)`
    /// opens it, `;;`/`;&` or `esac` closes it. A strip in an arm
    /// body runs only when the pattern matches, so it stays
    /// quiet like a strip in an `if` arm.
    strip_case_arm: bool,
    /// #1675: the (pattern, arm) state of enclosing
    /// `case` levels inside `%install`, outermost first: a nested
    /// `case` pushes the outer level's state here and its `esac`
    /// pops it back, so an inner `esac` cannot clear the outer
    /// arm. #1702: each entry also records how many `$(...)`
    /// substitutions were open when the level was pushed, so an
    /// `esac` inside a substitution closes only a level opened
    /// inside that same substitution.
    strip_case_saved: Vec<(bool, bool, usize)>,
    /// #1699: one entry per counted paren in the manual-strip
    /// scan, true when that paren opened a `$(...)` substitution:
    /// an `esac` inside a substitution belongs to a case opened
    /// inside that substitution, not the enclosing one, so it must
    /// not close the enclosing case. A parenthesised case-pattern
    /// opener (`(foo)`) pushes nothing -- one entry per counted
    /// paren, not per open paren.
    strip_paren_kinds: Vec<bool>,
    /// #1657: every plain `%pytest` invocation seen in `%check`
    /// (line number, line text, conditional context at the line),
    /// and every `%pytest_arch` invocation's conditional context.
    /// Flushed at the end of the run (`flush_python_pytest_arch`):
    /// a plain invocation stays quiet only where the `%pytest_arch`
    /// invocations jointly cover it: every build running the plain
    /// invocation also runs an arch variant.
    pytest_plain: Vec<(u32, String, Vec<CondFrame>)>,
    pytest_arch: Vec<Vec<CondFrame>>,
    // Silent-constructs scan state.
    sc_defines: Vec<(String, String)>,
    sc_main_name: Option<String>,
    sc_version: Option<String>,
    sc_release: Option<String>,
    sc_pkg_headers: Vec<SilentPkgHeader>,
    sc_files_names: Vec<String>,
    /// C7: a %files entry names a path under a test/tests directory, so
    /// the sources ship tests. Set during the %files walk, read by the
    /// missing-%check-section flush.
    files_has_tests: bool,
    sc_files_short: Vec<String>,
    sc_python_files: Vec<String>,
    sc_python_files_all: bool,
    sc_has_include: bool,
    sc_files_generated: bool,
    sc_files_unresolved: bool,
    sc_kmp: bool,
    sc_section: String,
    sc_non_shell_scriptlet: bool,
    sc_name_toks: [Option<String>; 3],
    sc_name_conflict: [bool; 3],
    sc_in_single: bool,
    sc_single_ansi: bool,
    sc_in_double: bool,
    sc_ctx: Vec<bool>,
    sc_heredocs: Vec<(String, bool, bool)>,
    sc_continuation: bool,
    sc_if_stack: Vec<bool>,
    sc_macro_open: bool,
    sc_candidates: Vec<(u32, String, String, bool)>,
    sc_assigned: Vec<String>,
}

impl SpecCheck {
    /// Build the check from the config (`PatchApplyingMacros`,
    /// `HardcodedLibPathExceptions`, `mini_mode`).
    pub fn new(config: &Config) -> Self {
        Self::with_tool_source(config, ToolSource::Path)
    }

    /// Probe for the required `rpm` tool under `source`. `rpm` is
    /// mandatory for spec parsing, so absence fails here with a clear
    /// message instead of deep inside the check.
    pub fn with_tool_source(config: &Config, source: ToolSource) -> Self {
        let patch_applying_macros = config
            .configuration
            .get("PatchApplyingMacros")
            .and_then(toml::Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(|v| v.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default();
        Self {
            mini_mode: config.mini_mode,
            suse_flavor: config.is_suse_flavor(),
            macro_re: macro_regex().clone(),
            applied_patch_rpm420_re: applied_patch_rpm420_re().clone(),
            applied_patch_re: applied_patch_re().clone(),
            applied_patch_p_re: applied_patch_p_re().clone(),
            applied_patch_pipe_re: applied_patch_pipe_re().clone(),
            applied_patch_i_re: applied_patch_i_re().clone(),
            suse_version_re: suse_version_re().clone(),
            sle_version_re: sle_version_re().clone(),
            make_check_re: make_check_re().clone(),
            dead_configure_flag_re: dead_configure_flag_re().clone(),
            rpm_buildroot_re: rpm_buildroot_re().clone(),
            libdir_re: libdir_re().clone(),
            description_lang_re: description_lang_re().clone(),
            deprecated_grep_re: deprecated_grep_re().clone(),
            tmpfiles_macro_re: tmpfiles_macro_re().clone(),
            obsolete_scriptlet_macro_re: obsolete_scriptlet_macro_re().clone(),
            parse_time_construct_re: parse_time_construct_re().clone(),
            buildroot_write_re: buildroot_write_re().clone(),
            sed_in_place_re: sed_in_place_re().clone(),
            rust_tier1_empty_test_re: rust_tier1_empty_test_re().clone(),
            rust_tier1_inline_fallback_re: rust_tier1_inline_fallback_re().clone(),
            depscript_override_re: depscript_override_re().clone(),
            depgen_disable_re: depgen_disable_re().clone(),
            patch_fuzz_override_re: patch_fuzz_override_re().clone(),
            compop_re: compop_re().clone(),
            setup_re: setup_re().clone(),
            autosetup_re: autosetup_re().clone(),
            autosetup_n_re: autosetup_n_re().clone(),
            autopatch_re: autopatch_re().clone(),
            patch_applying_macros,
            filelist_re: filelist_re().clone(),
            pkgname_re: pkgname_re().clone(),
            python_setup_test_re: python_setup_test_re().clone(),
            pytest_plain_re: pytest_plain_re().clone(),
            pytest_arch_re: pytest_arch_re().clone(),
            python_setup_install_re: python_setup_install_re().clone(),
            python_module_def_re: python_module_def_re().clone(),
            python_sitelib_glob_re: python_sitelib_glob_re().clone(),
            shared_dir_glob_re: shared_dir_glob_re().clone(),
            license_token_re: license_token_re().clone(),
            file_qualifier_re: file_qualifier_re().clone(),
            with_macro_empty_re: with_macro_empty_re().clone(),
            cmake_kf_re: cmake_kf_re().clone(),
            build_testing_re: build_testing_re().clone(),
            spec_file: None,
            spec_name: None,
            patches: BTreeMap::new(),
            patch_comment_block: Vec::new(),
            applied_patches: Vec::new(),
            patches_auto_applied: false,
            depscript_override: false,
            depgen_disabled: false,
            patch_fuzz_override: false,
            section: BTreeMap::new(),
            clean_body: Vec::new(),
            declarative: false,
            current_section: "package".to_string(),
            current_package: None,
            package_noarch: BTreeMap::new(),
            gcc_cxx_brs: Vec::new(),
            kf6_ecm_brs: Vec::new(),
            cond_stack: Vec::new(),
            cond_domains: BTreeMap::new(),
            cond_next_construct: 0,
            spec_only: false,
            license_sections: Vec::new(),
            license_section: None,
            license_preamble: true,
            license_tag_seen: false,
            copyright_comment_seen: false,
            license_tags_public_domain: true,
            license_in_install: false,
            license_install_dests: Vec::new(),
            license_install_join: String::new(),
            archive_source_seen: false,
            packaged_source_seen: false,
            body_lines: Vec::new(),
            prev_section: "package".to_string(),
            section_instance: 0,
            saw_cmake_kf: false,
            build_testing_on: false,
            install_post_nil: false,
            strip_if_depth: 0,
            strip_heredocs: Vec::new(),
            strip_join: String::new(),
            strip_join_start: None,
            strip_join_cond_empty: true,
            strip_paren_depth: 0,
            strip_subshell_if_depth: 0,
            strip_case_depth: 0,
            strip_case_pat: false,
            strip_case_arm: false,
            strip_case_saved: Vec::new(),
            strip_paren_kinds: Vec::new(),
            pytest_plain: Vec::new(),
            pytest_arch: Vec::new(),
            sc_defines: Vec::new(),
            sc_main_name: None,
            sc_version: None,
            sc_release: None,
            sc_pkg_headers: Vec::new(),
            sc_files_names: Vec::new(),
            files_has_tests: false,
            sc_files_short: Vec::new(),
            sc_python_files: Vec::new(),
            sc_python_files_all: false,
            sc_has_include: false,
            sc_files_generated: false,
            sc_files_unresolved: false,
            sc_kmp: false,
            sc_section: "package".to_string(),
            sc_non_shell_scriptlet: false,
            sc_name_toks: [None, None, None],
            sc_name_conflict: [false; 3],
            sc_in_single: false,
            sc_single_ansi: false,
            sc_in_double: false,
            sc_ctx: Vec::new(),
            sc_heredocs: Vec::new(),
            sc_continuation: false,
            sc_if_stack: Vec::new(),
            sc_macro_open: false,
            sc_candidates: Vec::new(),
            sc_assigned: Vec::new(),
            rpm: Self::probe_rpm(&source),
            rpm_needed: std::cell::Cell::new(false),
        }
    }

    /// Test entry point: `None` probes the live `PATH`, `Some(dir)`
    /// resolves `rpm` under `dir` instead of mutating the process
    /// environment.
    pub fn with_tool_dir(config: &Config, bin_dir: Option<&std::path::Path>) -> Self {
        Self::with_tool_source(config, test_source(bin_dir))
    }

    /// `rpm` is needed only by `check_specfile_error`, which the reference
    /// likewise gates on there being a spec file (SpecCheck.py:224-227), so
    /// probing must not be fatal: a binary-only lint never reaches the tool.
    fn probe_rpm(source: &ToolSource) -> Tool {
        let (rpm, _) = Tool::probe(source, "rpm", &["--version"]);
        rpm
    }

    /// `output.add_info` for spec findings: the line is the package's
    /// `current_linenum`, rendered as `file.spec:NN:`.
    fn info(&self, out: &mut Filter, pkg: &SpecPkg, level: Level, check: &str, details: &[&str]) {
        spec_add_info(out, level, pkg, pkg.current_linenum.get(), check, details);
    }

    /// The spec file's directory, for the `_sourcedir` macro define. Mirrors
    /// `str(Path(self._spec_file).parent)` (`.` for a bare filename).
    fn spec_file_dir(&self) -> String {
        let dir = self
            .spec_file
            .as_deref()
            .map(Path::new)
            .and_then(|p| p.parent())
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_default();
        if dir.is_empty() { ".".to_string() } else { dir }
    }
}

/// Whether a `%clean` body does nothing RPM's own clean logic
/// does not already do: empty, comments and conditional
/// directives aside, every command is an `rm` whose operands are
/// only the buildroot. A body removing anything else -- systemd
/// removes its generated `.lang` and debug list files beside the
/// buildroot (rpm#3658) -- does real work and is not superfluous.
/// Anything the scan cannot read as plain buildroot removal
/// counts as work, so an exotic body stays quiet rather than
/// drawing a finding it may not deserve.
fn clean_body_is_superfluous(lines: &[String]) -> bool {
    // Join backslash continuations into logical lines the way
    // the shell does: the backslash and newline vanish, with no
    // word boundary inserted, so a continuation can start the
    // next physical line inside a word. A comment runs to the
    // end of its physical line, so it is stripped before
    // joining: a trailing backslash inside one continues
    // nothing, and the command on the next line stands on its
    // own rather than folding into the comment. Whether a `#`
    // opens a comment therefore depends on the state the
    // previous physical line ended in -- inside a word or a
    // quote it is literal text -- and that state carries over.
    let mut logical: Vec<String> = Vec::new();
    let mut current = String::new();
    let mut state = ShellLineState::default();
    for line in lines {
        // Body lines keep their line terminator; only that is
        // stripped before judging what ends the line.
        let code = strip_shell_comment(line, &mut state);
        let code = code.strip_suffix('\n').unwrap_or(code);
        let code = code.strip_suffix('\r').unwrap_or(code);
        let trimmed = code.trim();
        // A conditional directive is one physical line: a
        // trailing backslash on it folds nothing after it.
        if current.is_empty()
            && parse_directive_line(trimmed)
                .is_some_and(|directive| ConditionalKind::classify(directive.token).is_some())
        {
            logical.push(trimmed.to_string());
            state = ShellLineState::default();
            continue;
        }
        // An even run of trailing backslashes is escaped pairs,
        // not a continuation, and a backslash before trailing
        // whitespace escapes that whitespace, not the newline:
        // only a backslash at the very end of the line joins.
        // Inside single quotes a backslash is literal, so it
        // joins nothing either; the open quote itself carries
        // the command onto the next line, newline included.
        let trailing = code.bytes().rev().take_while(|b| *b == b'\\').count();
        if trailing % 2 == 1 && state.quote != Some('\'') {
            let body = &code[..code.len() - 1];
            current.push_str(body);
            state.word_open =
                continuation_leaves_word_open(body, state.word_open) || state.quote.is_some();
        } else if state.quote.is_some() {
            current.push_str(code);
            current.push('\n');
            state.word_open = true;
        } else {
            current.push_str(code);
            logical.push(std::mem::take(&mut current));
            state = ShellLineState::default();
        }
    }
    if !current.is_empty() {
        logical.push(current);
    }
    logical.iter().all(|line| {
        let line = line.trim();
        if line.is_empty() {
            return true;
        }
        // Conditional directives structure the body; the commands
        // under them are judged on their own lines. The shared
        // conditional parser classifies the directive token, so
        // every form in rpm's family (`%ifarch`, `%ifos`, the
        // `%elif` forms, ...) counts, whatever whitespace
        // separates it from its arguments.
        if parse_directive_line(line)
            .is_some_and(|directive| ConditionalKind::classify(directive.token).is_some())
        {
            return true;
        }
        line.split(';')
            .flat_map(|part| part.split("&&"))
            .flat_map(|part| part.split("||"))
            .all(clean_command_is_superfluous)
    })
}

/// The shell state a physical line of a `%clean` body ends in,
/// carried into the next line when a continuation or an open
/// quote joins them: the quote still open, if any, and whether
/// the line ended inside a word, so a `#` opening the next
/// line is literal text rather than a comment.
#[derive(Default)]
struct ShellLineState {
    quote: Option<char>,
    word_open: bool,
}

/// Whether the text before a continuation backslash ends
/// inside a word: its last character is neither unescaped
/// whitespace nor an operator a comment can follow, or it is
/// escaped (`\ ` keeps the word open). An empty body -- a
/// line holding only the continuation -- keeps the state the
/// line before it ended in.
fn continuation_leaves_word_open(body: &str, was_open: bool) -> bool {
    let Some(last) = body.chars().last() else {
        return was_open;
    };
    let escaped = body[..body.len() - last.len_utf8()]
        .bytes()
        .rev()
        .take_while(|b| *b == b'\\')
        .count()
        % 2
        == 1;
    escaped || !matches!(last, ' ' | '\t' | ';' | '&' | '|' | '(' | ')')
}

/// The line up to its shell comment: a `#` at the start of a
/// word, outside quotes, comments out the rest of the physical
/// line. A `#` inside a word or quotes (`%{buildroot}#x`,
/// `"# note"`, `${#var}`) is literal text, and an escaped `\#`
/// starts no comment either. `state` carries the quote and
/// word-boundary context in from the previous physical line
/// and takes the quote this line ends in back out.
fn strip_shell_comment<'a>(line: &'a str, state: &mut ShellLineState) -> &'a str {
    let mut quote: Option<char> = state.quote;
    // A line opening inside a word has a word character before
    // it, so a leading `#` is literal; whitespace or an
    // operator before a later `#` still opens a comment.
    let mut prev: Option<char> = state.word_open.then_some('x');
    let mut chars = line.char_indices();
    while let Some((i, c)) = chars.next() {
        match quote {
            // Single quotes take no escapes.
            Some('\'') => {
                if c == '\'' {
                    quote = None;
                }
            }
            Some(_) => {
                if c == '\\' {
                    chars.next();
                } else if c == '"' {
                    quote = None;
                }
            }
            None => match c {
                '\\' => {
                    chars.next();
                }
                '\'' | '"' => quote = Some(c),
                '#' if prev
                    .is_none_or(|p| matches!(p, ' ' | '\t' | ';' | '&' | '|' | '(' | ')')) =>
                {
                    state.quote = None;
                    return &line[..i];
                }
                _ => {}
            },
        }
        prev = Some(c);
    }
    state.quote = quote;
    line
}

/// One command of a `%clean` body: an `rm` of the buildroot only,
/// in its plain and conditional-macro spellings, or a no-op
/// fallback (`:`/`true`) behind one. A redirection counts only
/// when it is known harmless -- discarding output to
/// `/dev/null`, or duping/closing a descriptor: a redirection to
/// a real file creates or truncates it, which is work beyond
/// removing the buildroot, glued to the operand
/// (`%{buildroot}>cleanup.log`) or standing apart alike.
fn clean_command_is_superfluous(command: &str) -> bool {
    let command = command.trim();
    if command.is_empty() || command == ":" || command == "true" {
        return true;
    }
    // `%{?buildroot:<command>}` runs the command only when the
    // buildroot macro is set; judge the command inside.
    let command = match command
        .strip_prefix("%{?buildroot:")
        .and_then(|inner| inner.strip_suffix('}'))
    {
        Some(inner) => inner.trim(),
        None => command,
    };
    let parts = clean_command_parts(command);
    let mut parts = parts.iter();
    match parts.next() {
        Some(CleanPart::Word(word))
            if matches!(word.as_str(), "rm" | "%__rm" | "%{__rm}" | "/bin/rm") => {}
        _ => return false,
    }
    let mut options_done = false;
    while let Some(part) = parts.next() {
        match part {
            CleanPart::Word(word) => {
                let word = strip_token_quotes(word);
                if !options_done && word == "--" {
                    options_done = true;
                    continue;
                }
                // A flag carries a letter or a long name: a bare
                // `-` is an operand naming a file, and after `--`
                // every word is an operand.
                let flag = !options_done && word.len() > 1 && word.starts_with('-');
                if !flag
                    && !matches!(
                        word,
                        "%{buildroot}"
                            | "%buildroot"
                            | "%{?buildroot}"
                            | "$RPM_BUILD_ROOT"
                            | "${RPM_BUILD_ROOT}"
                            | "%{buildroot}/"
                            | "$RPM_BUILD_ROOT/"
                            | "%{buildroot}/*"
                            | "$RPM_BUILD_ROOT/*"
                    )
                {
                    return false;
                }
            }
            CleanPart::Redirect { op, target } => {
                // A standalone operator takes the next word as
                // its target; a missing or non-word target is
                // not a shape this scan can call harmless.
                let target = match target {
                    Some(target) => target.as_str(),
                    None => match parts.next() {
                        Some(CleanPart::Word(word)) => word.as_str(),
                        _ => return false,
                    },
                };
                if !clean_redirect_is_harmless(op, target) {
                    return false;
                }
            }
        }
    }
    true
}

/// Whether a redirection does nothing beyond discarding output
/// or rearranging descriptors: its target is `/dev/null`, or a
/// descriptor dup/close (`2>&1`, `>&-`). A here-document,
/// here-string or read/write open is never harmless here, and
/// neither is a target this scan cannot read as one of those.
fn clean_redirect_is_harmless(op: &str, target: &str) -> bool {
    let target = strip_token_quotes(target);
    // The operator without its descriptor prefix (`2>`, `&>>`).
    let op = op.trim_start_matches(|c: char| c.is_ascii_digit());
    let op = op.strip_prefix('&').unwrap_or(op);
    match op {
        ">&" | "<&" => {
            target == "/dev/null"
                || target == "-"
                || (!target.is_empty() && target.bytes().all(|b| b.is_ascii_digit()))
        }
        ">" | ">>" | ">|" | "<" => target == "/dev/null",
        _ => false,
    }
}

/// One part of a `%clean` command: a word, or a redirection
/// operator with its target when the target is glued to it
/// (`2>/dev/null`); a standalone operator (`> /dev/null`) leaves
/// the target as the following word.
enum CleanPart {
    Word(String),
    Redirect { op: String, target: Option<String> },
}

/// Split a `%clean` command into words and redirections the way
/// the shell does: a redirection operator ends the word before
/// it even when glued to it (`%{buildroot}>cleanup.log` is the
/// operand, the operator and its target), quoted text is one
/// word with its quotes kept, and a `#` at the start of a word
/// opens a comment. Anything else shell-shaped (`|`, a lone
/// `&`) stays a word of its own, which the caller then reads as
/// work it cannot call plain buildroot removal.
fn clean_command_parts(command: &str) -> Vec<CleanPart> {
    let chars: Vec<char> = command.chars().collect();
    let mut parts = Vec::new();
    let mut word = String::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if matches!(c, ' ' | '\t') {
            if !word.is_empty() {
                parts.push(CleanPart::Word(std::mem::take(&mut word)));
            }
            i += 1;
            continue;
        }
        if c == '#' && word.is_empty() {
            break;
        }
        if c == '\'' || c == '"' {
            // Quoted text joins the word, quotes included; a
            // redirection inside quotes is literal text.
            word.push(c);
            i += 1;
            while i < chars.len() && chars[i] != c {
                if c == '"' && chars[i] == '\\' && i + 1 < chars.len() {
                    word.push(chars[i]);
                    i += 1;
                }
                word.push(chars[i]);
                i += 1;
            }
            if i < chars.len() {
                word.push(chars[i]);
                i += 1;
            }
            continue;
        }
        // `&>`/`&>>` redirect both streams; a lone `&` or `|`
        // is a word the caller rejects.
        let amp_redirect = c == '&' && chars.get(i + 1) == Some(&'>');
        if c == '>' || c == '<' || amp_redirect {
            // A word of digits alone before the operator is its
            // descriptor prefix (`2>`); any other word ends here.
            let mut op = String::new();
            if !word.is_empty() && word.bytes().all(|b| b.is_ascii_digit()) {
                op.push_str(&word);
                word.clear();
            } else if !word.is_empty() {
                parts.push(CleanPart::Word(std::mem::take(&mut word)));
            }
            if amp_redirect {
                op.push('&');
                i += 1;
            }
            // The operator itself: the longest of the shell's
            // forms starting here.
            let rest: String = chars[i..].iter().take(3).collect();
            let op_len = if rest.starts_with("<<<") {
                3
            } else if ["<<", ">>", ">&", "<&", "<>", ">|"]
                .iter()
                .any(|form| rest.starts_with(form))
            {
                2
            } else {
                1
            };
            op.extend(&chars[i..i + op_len]);
            i += op_len;
            // A glued target runs to the next whitespace or
            // operator; quoted target text keeps its quotes.
            let mut target = String::new();
            while i < chars.len() {
                let t = chars[i];
                if t.is_whitespace() || matches!(t, '>' | '<' | '|' | '&' | ';') {
                    break;
                }
                if t == '\'' || t == '"' {
                    target.push(t);
                    i += 1;
                    while i < chars.len() && chars[i] != t {
                        target.push(chars[i]);
                        i += 1;
                    }
                    if i < chars.len() {
                        target.push(chars[i]);
                        i += 1;
                    }
                    continue;
                }
                target.push(t);
                i += 1;
            }
            parts.push(CleanPart::Redirect {
                op,
                target: (!target.is_empty()).then_some(target),
            });
            continue;
        }
        word.push(c);
        i += 1;
    }
    if !word.is_empty() {
        parts.push(CleanPart::Word(word));
    }
    parts
}

/// The grounds on which a payload spec's file name is consistent
/// with the package, judged separately because `check_source`'s
/// selection prefers the header ground over the declared one.
struct NameVerdict {
    /// The file is named after the source RPM's header name — the
    /// container OBS names after the build job, so a payload file
    /// carrying it is the ordinary case.
    header: bool,
    /// The file is named after a name the spec's own `Name:`
    /// declarations can produce: a multibuild spec declares one
    /// name per flavour branch while the payload file keeps one of
    /// the declared names (util-linux-systemd and python-libmount
    /// both carry util-linux.spec).
    declared: bool,
}

impl NameVerdict {
    /// The file is inconsistent only when it matches neither name.
    fn consistent(&self) -> bool {
        self.header || self.declared
    }
}

/// Judge a payload spec's file name on both grounds. A declaration
/// whose expansion the preamble cannot determine produces an
/// unconstrained pattern, which constrains nothing and is set
/// aside; the remaining declarations judge the declared ground.
/// The header ground decides alone when no declaration constrains
/// the name — a preamble declaring no `Name:`, every declaration
/// unconstrained, or a payload file that cannot be opened.
fn spec_name_verdict(
    pkg: &Pkg,
    f: &crate::pkg::pkgfile::PkgFile,
    spec: Option<&SpecPkg>,
) -> NameVerdict {
    let header = f.name == format!("{}.spec", pkg.name);
    let declared = spec
        .and_then(|spec| spec.declared_name_patterns())
        .map(|patterns| {
            let stem = f.name.strip_suffix(".spec").unwrap_or(&f.name);
            patterns
                .iter()
                .filter(|p| !p.is_unconstrained())
                .any(|p| p.matches(stem))
        })
        .unwrap_or(false);
    NameVerdict { header, declared }
}

impl Check for SpecCheck {
    fn name(&self) -> &'static str {
        "SpecCheck"
    }

    fn skipped(&self) -> Vec<String> {
        if !self.rpm_needed.get() || self.rpm.is_present() {
            Vec::new()
        } else {
            vec!["rpm not found: specfile-error not checked".to_string()]
        }
    }

    /// `check_source`: find the spec file in the SRPM's file list and run
    /// the spec checks on it.
    fn check_source(&mut self, pkg: &Pkg, config: &Config, out: &mut Filter) {
        // Verdict and selection are separate computations over the
        // same per-file judgements: the verdict judges every `.spec`
        // file in the source (the finding fires when none of them is
        // consistent on either ground), the selection picks the file
        // the spec checks run on — the first the header names, else
        // the first a declaration names, else the last. Each payload
        // spec is opened once, for its verdict; the selection reuses
        // that opened spec. The selection considers only specs that
        // opened, in each tier — header-named first, then
        // declaration-named, then the last readable one — so a payload
        // file that vanished between the SRPM listing and the read
        // leaves its tier to a readable file.
        let scans: Vec<(&crate::pkg::pkgfile::PkgFile, Option<SpecPkg>, NameVerdict)> = pkg
            .files
            .iter()
            .filter(|f| f.name.ends_with(".spec"))
            .map(|f| {
                let spec = SpecPkg::open(Path::new(&f.path)).ok();
                let verdict = spec_name_verdict(pkg, f, spec.as_ref());
                (f, spec, verdict)
            })
            .collect();

        if scans.is_empty() {
            add_info(out, Level::Error, pkg, "no-spec-file", &[]);
        }
        if !scans.is_empty() && scans.iter().all(|(_, _, verdict)| !verdict.consistent()) {
            add_info(out, Level::Error, pkg, "invalid-spec-name", &[]);
        }

        let selected = scans
            .iter()
            .filter(|(_, spec, _)| spec.is_some())
            .find(|(_, _, verdict)| verdict.header)
            .or_else(|| {
                scans
                    .iter()
                    .filter(|(_, spec, _)| spec.is_some())
                    .find(|(_, _, verdict)| verdict.declared)
            })
            .or_else(|| scans.iter().filter(|(_, spec, _)| spec.is_some()).last());
        if let Some((f, Some(spec_pkg), _)) = selected {
            self.spec_name = Some(f.name.clone());
            self.check_spec(spec_pkg, config, out);
            self.check_qt_source_deps(pkg, spec_pkg, out);
        }
    }

    /// `check_spec`: run the spec checks over a `.spec` input.
    fn check_spec(&mut self, pkg: &SpecPkg, config: &Config, out: &mut Filter) {
        // `error_details` for `-v`/`--explain`, set in `__init__` in the
        // reference.
        Self::register_error_details(config, out);

        self.spec_file = Some(pkg.name.clone());

        if !pkg.utf8 {
            let detail = self.spec_name.clone().unwrap_or_else(|| pkg.name.clone());
            self.info(out, pkg, Level::Error, "non-utf8-spec-file", &[&detail]);
        }

        self.spec_only = true;
        pkg.current_linenum.set(Some(0));
        for line in &pkg.lines {
            pkg.current_linenum
                .set(Some(pkg.current_linenum.get().unwrap_or(0) + 1));
            self.check_line(pkg, out, line);
        }
        pkg.current_linenum.set(None);
        // A continuation left open at the end of the file is
        // scanned rather than dropped.
        self.flush_manual_strip(pkg, out);
        self.flush_license_marking(pkg, out);
        self.flush_check_soundness(pkg, out);
        self.flush_python_pytest_arch(pkg, out);
        self.flush_silent_constructs(pkg, out);
        self.flush_gcc_cxx_kf6(pkg, out);
        if !self.declarative {
            for sec in ["prep", "build", "install", "check"] {
                if self.section.get(sec).copied().unwrap_or(0) == 0 {
                    let check = format!("no-%{sec}-section");
                    // Deliberate divergence: a missing %check
                    // section is advisory (info); the other missing
                    // sections stay warnings.
                    let level = if sec == "check" {
                        Level::Info
                    } else {
                        Level::Warning
                    };
                    self.info(out, pkg, level, &check, &[]);
                    // C7: the sources ship test files but the spec runs
                    // no %check -- a warning, not just the Info above.
                    if sec == "check" && self.files_has_tests {
                        self.info(
                            out,
                            pkg,
                            Level::Warning,
                            "no-%check-section-with-tests",
                            &[],
                        );
                    }
                }
            }
        }
        if self.section.get("clean").copied().unwrap_or(0) > 0
            && clean_body_is_superfluous(&self.clean_body)
        {
            self.info(out, pkg, Level::Error, "superfluous-%clean-section", &[]);
        }
        if self.section.get("changelog").copied().unwrap_or(0) > 1 {
            self.info(
                out,
                pkg,
                Level::Warning,
                "more-than-one-%changelog-section",
                &[],
            );
        }
        if self.section.get("changelog").copied().unwrap_or(0) == 0 {
            self.info(out, pkg, Level::Error, "no-%changelog-section", &[]);
        }
        if !self.copyright_comment_seen {
            self.info(out, pkg, Level::Warning, "no-copyright-comment", &[]);
        }
        if self.depscript_override && !self.depgen_disabled {
            self.info(
                out,
                pkg,
                Level::Warning,
                "depscript-without-disabling-depgen",
                &[],
            );
        }
        if self.patch_fuzz_override {
            self.info(out, pkg, Level::Warning, "patch-fuzz-is-changed", &[]);
        }
        if !self.patches_auto_applied {
            let patches: Vec<(i64, String)> =
                self.patches.iter().map(|(n, f)| (*n, f.clone())).collect();
            for (pnum, pfile) in &patches {
                if !self.applied_patches.contains(pnum) {
                    let tag = format!("Patch{pnum}:");
                    self.info(
                        out,
                        pkg,
                        Level::Warning,
                        "patch-not-applied",
                        &[&tag, pfile],
                    );
                }
            }
            // The inverse: a `%patch` reference to a `PatchN:` that is
            // never defined. Same severity as `patch-not-applied`.
            let mut referenced: Vec<i64> = self.applied_patches.clone();
            referenced.sort_unstable();
            referenced.dedup();
            for pnum in referenced {
                if !self.patches.contains_key(&pnum) {
                    let tag = format!("Patch{pnum}:");
                    self.info(out, pkg, Level::Warning, "patch-not-defined", &[&tag]);
                }
            }
        }

        if self.spec_file.is_none() {
            return;
        }
        if !self.mini_mode {
            let parse_failure_reported = self.check_specfile_error(pkg, out);
            self.check_invalid_url(pkg, out, parse_failure_reported);
            self.check_parse_time_cpu_count(pkg, out);
        }
    }

    fn reset(&mut self) {
        self.spec_file = None;
        self.spec_name = None;
        self.patches.clear();
        self.patch_comment_block.clear();
        self.applied_patches.clear();
        self.patches_auto_applied = false;
        self.depscript_override = false;
        self.depgen_disabled = false;
        self.patch_fuzz_override = false;
        self.section.clear();
        self.clean_body.clear();
        self.declarative = false;
        self.current_section = "package".to_string();
        self.current_package = None;
        self.package_noarch.clear();
        self.gcc_cxx_brs.clear();
        self.kf6_ecm_brs.clear();
        self.cond_stack.clear();
        self.cond_domains.clear();
        self.cond_next_construct = 0;
        self.spec_only = false;
        self.license_sections.clear();
        self.license_section = None;
        self.license_preamble = true;
        self.license_tag_seen = false;
        self.copyright_comment_seen = false;
        self.license_tags_public_domain = true;
        self.license_in_install = false;
        self.license_install_dests.clear();
        self.license_install_join.clear();
        self.archive_source_seen = false;
        self.packaged_source_seen = false;
        self.body_lines.clear();
        self.prev_section = "package".to_string();
        self.section_instance = 0;
        self.saw_cmake_kf = false;
        self.build_testing_on = false;
        self.install_post_nil = false;
        self.strip_if_depth = 0;
        self.strip_heredocs.clear();
        self.strip_join.clear();
        self.strip_join_start = None;
        self.strip_join_cond_empty = true;
        self.strip_paren_depth = 0;
        self.strip_subshell_if_depth = 0;
        self.strip_case_depth = 0;
        self.strip_case_pat = false;
        self.strip_case_arm = false;
        self.strip_case_saved.clear();
        self.strip_paren_kinds.clear();
        self.pytest_plain.clear();
        self.pytest_arch.clear();
        self.sc_defines.clear();
        self.sc_main_name = None;
        self.sc_version = None;
        self.sc_release = None;
        self.sc_pkg_headers.clear();
        self.sc_files_names.clear();
        self.files_has_tests = false;
        self.sc_files_short.clear();
        self.sc_python_files.clear();
        self.sc_python_files_all = false;
        self.sc_has_include = false;
        self.sc_files_generated = false;
        self.sc_files_unresolved = false;
        self.sc_kmp = false;
        self.sc_section = "package".to_string();
        self.sc_non_shell_scriptlet = false;
        self.sc_name_toks = [None, None, None];
        self.sc_name_conflict = [false; 3];
        self.sc_reset_shell();
        self.sc_candidates.clear();
        self.sc_assigned.clear();
    }
}

impl SpecCheck {
    /// Parse the spec with the `rpm` tool and forward its diagnostics
    /// (`SpecCheck.py:300-322`). Returns whether a fatal parse failure
    /// is reported by a `specfile-error` finding that survives the
    /// filter: the child signals a fatal failure with a non-zero exit
    /// or its `can't parse` summary line, and the surviving count is
    /// the `results()` delta around the forwarding below, so a finding
    /// the filter suppresses counts as unreported. The caller uses
    /// this to tell a parse failure reported here from one only the
    /// spec parser saw.
    fn check_specfile_error(&self, pkg: &SpecPkg, out: &mut Filter) -> bool {
        self.rpm_needed.set(true);
        let spec_file = self.spec_file.as_deref().unwrap_or("");
        let define = format!("_sourcedir {}", self.spec_file_dir());
        // The reference lets a missing `rpm` raise here (no try/except around
        // the subprocess). Skipping is this project's standing treatment for an
        // absent tool -- see the PostCheck interpreter and BashismsCheck
        // checkbashisms entries -- and keeps a missing rpm from aborting the
        // whole run instead of one check.
        let Some(mut cmd) = self.rpm.command() else {
            return false;
        };
        cmd.args(["-q", "--qf=", "-D", &define, "--specfile", spec_file]);
        cmd.env("LC_ALL", "en_US.UTF-8");
        cmd.env("LANGUAGE", "en_US");
        cmd.stderr(Stdio::piped());
        cmd.stdout(Stdio::null());
        // A spawn failure after a successful probe (a transient
        // fork/exec failure) degrades like a missing tool -- the
        // check reports nothing -- instead of panicking the run.
        let Ok(output) = spawn_with_retry(|| cmd.output()) else {
            return false;
        };
        let fatal_exit = !output.status.success();
        let stderr = match String::from_utf8(output.stderr) {
            Ok(stderr) => stderr,
            Err(e) => {
                // Level follows specfile-error's W levelling
                // (issue #699; see the stderr loop below).
                self.info(
                    out,
                    pkg,
                    Level::Warning,
                    "specfile-error",
                    &[&e.to_string()],
                );
                // An undecodable stderr reports an encoding failure of
                // the child's output, a distinct finding from a parse
                // failure: the parse-failure fallback stays armed.
                return false;
            }
        };
        let fatal = fatal_exit || stderr.lines().any(|line| line.contains("can't parse"));
        let count_errors = |out: &Filter| {
            out.results()
                .iter()
                .filter(|(check, _)| check == "specfile-error")
                .count()
        };
        let errors_before = count_errors(out);
        for line in stderr.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            if line.contains("warning:") {
                self.info(out, pkg, Level::Warning, "specfile-warning", &[line]);
            } else {
                // W level (issue #699 levelling, ledgered in
                // tests/parity/divergences.toml). The parse environment
                // lacks the distro macro context (Factory prjconf plus
                // the macro-providing packages). The
                // 20261018 Factory sweep's 22,528 firings across 6,876
                // srcpkgs are overwhelmingly missing-context artefacts
                // (unknown tags for macros the parse environment lacks),
                // not broken specs; at E they would fail about 40% of
                // Factory under the #699 exit doctrine.
                self.info(out, pkg, Level::Warning, "specfile-error", &[line]);
            }
        }
        fatal && count_errors(out) > errors_before
    }

    /// Check `Source`/`Patch` URLs via the spec parser (`_check_invalid_url`).
    /// Uses librpm's `Spec::parse` — the same C parser the reference reaches
    /// through `TransactionSet().parseSpec` — so the expanded source URLs
    /// match.
    fn check_invalid_url(&self, pkg: &SpecPkg, out: &mut Filter, parse_failure_reported: bool) {
        use librpm::build::SpecFlags;
        let spec_file = self.spec_file.as_deref().unwrap_or("");
        let _ = pkg_init();
        // The define, the parse, the pop, the source iteration below and
        // the parsed spec's drop at the end of the check all touch
        // process-global librpm state, so the macro lock is held for the
        // whole check: no sibling worker's sequence interleaves with any
        // of it. `parsed` is declared after the guard so it drops first.
        let _macro_guard = crate::pkg::global_macro_lock();
        let macros = librpm::macro_context::MacroContext::default();
        let _ = macros.define(&format!("_sourcedir {}", self.spec_file_dir()), 0);
        let parsed =
            librpm::build::Spec::parse(spec_file, SpecFlags::ANYARCH | SpecFlags::FORCE, None);
        let _ = macros.pop("_sourcedir");
        let Some(parsed) = parsed else {
            // The reference also reports librpm's error text here, which
            // `Spec::parse` does not surface (ledgered). When the `rpm`
            // child already reported this fatal parse failure with a
            // finding that survived the filter, that report is the
            // only one: the fallback detail is the bare spec path,
            // so emitting it too would state the same failure twice
            // (ledgered). The level is specfile-error's W
            // (issue #699 levelling).
            if !parse_failure_reported {
                self.info(out, pkg, Level::Warning, "specfile-error", &[spec_file]);
            }
            return;
        };
        for src in parsed.sources() {
            // `rpmSpecSrcFilename(src, 1)`: the expanded URL, exactly what
            // the reference's `spec.sources` yields as `url`.
            let url = src.full_path();
            let num = src.num();
            let is_source = src.is_source();
            let tag = format!("{}{num}", if is_source { "Source" } else { "Patch" });
            match url_shape(url) {
                // A bare filename is not a URL and is not required to be
                // one: nothing to validate. Deliberate divergence from the
                // reference _check_invalid_url (ledgered).
                UrlShape::NotAUrl => continue,
                // A scheme with no host is a malformed URL.
                UrlShape::NoHost => {
                    let tag = format!("{tag}:");
                    self.info(out, pkg, Level::Warning, "invalid-url", &[&tag, url]);
                }
                // A parsed URL, and one whose authority the parser
                // rejects but whose text netloc the reference counts
                // as present: nothing to validate.
                UrlShape::WithHost { .. } | UrlShape::Malformed => {}
            }
        }
    }

    /// Check for job-count macros that expand to a literal CPU count
    /// while the spec is parsed (`parse-time-cpu-count`).
    ///
    /// `%jobs`, `%_smp_build_ncpus` and `%_smp_build_nthreads` expand at
    /// parse time, so the parsing machine's CPU count is stored in the
    /// source rpm -- and, through the source digest every binary rpm
    /// records, in the binaries. The run-time forms (`%{?_smp_mflags}`,
    /// `%make_build`, `${RPM_BUILD_NCPUS}` in shell) only resolve when
    /// the build script runs. To tell the two apart the spec is parsed
    /// once more with the three macros defined to a sentinel value:
    /// each line of the parsed spec text that carries the sentinel as
    /// a token stored a parse-time CPU count. Parsing (rather than
    /// scanning the raw text) is what keeps dead `%if` branches,
    /// `%define` bodies, escaped `%%jobs` and constant `%{?jobs:-n 4}`
    /// bodies silent.
    fn check_parse_time_cpu_count(&self, pkg: &SpecPkg, out: &mut Filter) {
        use librpm::build::SpecFlags;
        // No raw-text prefilter: the judged macros can also reach the
        // parse through conditional or spaced spellings the raw lines
        // do not literally carry, and through `%include`d files whose
        // content is not in `pkg.lines` at all, so every spec file
        // gets the probe parse.
        let Some(spec_file) = self.spec_file.as_deref().filter(|f| !f.is_empty()) else {
            return;
        };
        // A sentinel already present in the raw spec would also match
        // the literal text, not just macro expansions, so use the first
        // candidate the raw spec does not carry as a token.
        let sentinel = [
            "7182818284",
            "17182818284",
            "27182818284",
            "37182818284",
            "47182818284",
            "57182818284",
            "67182818284",
            "77182818284",
            "87182818284",
            "97182818284",
        ]
        .into_iter()
        .find(|cand| {
            !pkg.lines
                .iter()
                .any(|line| Self::sentinel_in_line(line, cand))
        })
        .unwrap_or("7182818284");
        // The probe sequence touches process-global librpm state, so
        // it runs in a block holding the macro lock and the rpmlog
        // mask; both guards are released before any finding is
        // emitted.
        let matched: Vec<String> = {
            let _ = pkg_init();
            // The probe, the defines, the parse, the section read, the
            // pops and the parsed spec's drop all touch process-global
            // librpm state, so the macro lock is held for the whole
            // sequence, exactly as in `check_invalid_url`. `parsed` is
            // declared after the guard so it drops first.
            let _macro_guard = crate::pkg::global_macro_lock();
            // The re-parse is internal machinery: its only output is
            // the findings below, and the spec's parse diagnostics are
            // already reported from the `rpm` child's output in
            // `check_specfile_error`. librpm logs through rpmlog while
            // parsing -- a macro a previous parse left defined in the
            // global context makes it warn about macros expanded in
            // comments, for example -- so the whole sequence runs with
            // rpmlog masked to critical, the treatment
            // `SignatureCheck`'s verified reads use. The mask is
            // declared after the macro guard so it drops before the
            // lock is released.
            let _rpmlog_mask = crate::pkg::RpmlogMask::hush();
            let macros = librpm::macro_context::MacroContext::default();
            // Snapshot the effective state of the judged macros and
            // of the `_sourcedir` define below. A parse pushes the
            // spec's own defines of them into the global context,
            // where they outlive the parse, and one of this check's
            // pops could then remove the spec's entry instead of the
            // sentinel, stranding the sentinel in the context. The
            // state found here is restored before leaving, so the
            // check leaves the context as it found it.
            let expansion =
                |name: &str| macros.expand(&format!("%{{?{name}}}")).unwrap_or_default();
            let before = [
                ("_sourcedir", expansion("_sourcedir")),
                ("jobs", expansion("jobs")),
                ("_smp_build_ncpus", expansion("_smp_build_ncpus")),
                ("_smp_build_nthreads", expansion("_smp_build_nthreads")),
            ];
            let _ = macros.define(&format!("_sourcedir {}", self.spec_file_dir()), 0);
            // A distribution macro file may already map a judged
            // macro to the run-time `${RPM_BUILD_NCPUS}`; a sentinel
            // define would shadow that mapping and report the run-time
            // form as a parse-time one. Probe every judged macro's
            // expansion before defining anything and leave the
            // run-time-mapped ones alone. A spec's own `%define` of a
            // judged macro needs no probe: defined at spec level, it
            // overrides the sentinel (see below) by itself.
            let is_run_time = |idx: usize| before[idx].1.trim() == "${RPM_BUILD_NCPUS}";
            // Level -7 is RMIL_CMDLINE, the level `rpmspec --define`
            // uses: above the macro files (-13), so the sentinel
            // replaces the host's own job-count definitions, but below
            // the spec's `%define` (-3) and `%global` (0), so a spec
            // that defines these macros itself keeps its own
            // expansion.
            let mut defined: Vec<&str> = Vec::new();
            for (idx, (name, _)) in before.iter().enumerate().skip(1) {
                if !is_run_time(idx) {
                    let _ = macros.define(&format!("{name} {sentinel}"), -7);
                    defined.push(name);
                }
            }
            let parsed =
                librpm::build::Spec::parse(spec_file, SpecFlags::ANYARCH | SpecFlags::FORCE, None);
            for name in defined.iter().rev() {
                let _ = macros.pop(name);
            }
            // Restore the snapshotted state: pop entries the sequence
            // added (a spec define of one of the names, or a sentinel
            // the pops above did not reach) until the incoming
            // expansion is effective again. A pop that fails leaves
            // the context as it stands and ends that name's restore:
            // the comparison cannot be driven further.
            for (name, target) in &before {
                for _ in 0..16 {
                    if expansion(name) == *target || !macros.is_defined(name) {
                        break;
                    }
                    if macros.pop(name).is_err() {
                        log::debug!("restoring macro {name}: pop failed");
                        break;
                    }
                }
                if expansion(name) != *target && !target.is_empty() {
                    // The level the value was defined at is not
                    // readable back from the context, so the value
                    // returns at command-line level: above the macro
                    // files it may have come from, still below a
                    // spec's own `%define` and `%global`. The value is
                    // exact; only its precedence can rise.
                    let _ = macros.define(&format!("{name} {target}"), -7);
                }
            }
            // A spec that does not parse is already reported through
            // `specfile-error`; there is no parsed text to judge.
            let mut matched = Vec::new();
            if let Some(parsed) = parsed
                && let Some(text) = parsed.get_section(librpm::build::Section::NONE)
            {
                matched = text
                    .lines()
                    .filter(|line| Self::sentinel_in_line(line, sentinel))
                    .map(|line| line.trim().to_string())
                    .collect();
            }
            matched
        };
        for line in matched {
            self.info(out, pkg, Level::Warning, "parse-time-cpu-count", &[&line]);
        }
    }

    /// Whether `line` carries `sentinel` as a token: an occurrence
    /// flanked by non-digit characters or the line's edges. The
    /// sentinel is digits-only, so only a digit neighbour can extend
    /// it into a longer number: an expansion glued to a letter (the
    /// `-j` of a stored `%jobs` in `-j<sentinel>`) is still a stored
    /// expansion, while an unrelated longer number merely containing
    /// the sentinel's digits is not.
    fn sentinel_in_line(line: &str, sentinel: &str) -> bool {
        line.match_indices(sentinel).any(|(i, _)| {
            let before_ok = i == 0 || !line.as_bytes()[i - 1].is_ascii_digit();
            let end = i + sentinel.len();
            let after_ok = end == line.len() || !line.as_bytes()[end].is_ascii_digit();
            before_ok && after_ok
        })
    }

    fn check_line(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        self.checkline_cond_stack(line);
        self.checkline_silent_constructs(pkg, out, line);
        self.checkline_declarative(line);
        self.checkline_break_space(pkg, out, line);
        self.checkline_license_marking(pkg, line);
        if self.checkline_section(pkg, out, line) {
            // A section header ends a pending manual-strip
            // continuation: flush it here, at its start line,
            // rather than on the next body line.
            self.flush_manual_strip(pkg, out);
            return;
        }
        if self.current_section == "clean" {
            self.clean_body.push(line.to_string());
        }
        self.checkline_copyright_comment(line);
        self.note_body_line(pkg, line);
        self.checkline_buildroot_usage(pkg, out, line);
        self.checkline_buildroot_write_in_check(pkg, out, line);
        self.checkline_rust_tier1_arches_empty_fallback(pkg, out, line);
        self.checkline_make_check(pkg, out, line);
        self.checkline_dead_configure_flag(pkg, out, line);
        self.checkline_manual_strip(pkg, out, line);
        self.checkline_setup(pkg, out, line);
        self.checkline_autopatch(pkg, out, line);
        self.checkline_patch_applying_macros(pkg, out, line);
        self.checkline_applied_patch(pkg, out, line);
        self.checkline_package(pkg, out, line);
        self.checkline_changelog(pkg, out, line);
        self.checkline_files(pkg, out, line);
        self.checkline_deprecated_grep(pkg, out, line);
        self.checkline_obsolete_tmpfiles_macro(pkg, out, line);
        self.checkline_obsolete_scriptlet_macro(pkg, out, line);
        self.checkline_parse_time_construct_in_tag(pkg, out, line);
        self.checkline_macros_in_comments(pkg, out, line);
        self.checkline_python_setup_test(pkg, out, line);
        self.checkline_python_pytest(pkg, line);
        self.checkline_python_setup_install(pkg, out, line);
        self.checkline_python_module_def(pkg, out, line);
        self.checkline_python_sitelib_glob(pkg, out, line);
        self.checkline_shared_dir_glob(pkg, out, line);
        self.checkline_with_macro_empty(pkg, out, line);
    }

    fn checkline_declarative(&mut self, line: &str) {
        if self.declarative {
            return;
        }
        self.declarative = tag_named(line, &["BuildSystem"]).is_some_and(|tag| {
            tag.indent == 0 && tag.qualifier.is_none() && !tag.whitespace_before_colon
        });
        if self.declarative {
            // Implicit %prep.
            self.patches_auto_applied = true;
        }
    }

    fn checkline_break_space(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        // Upstream rpmlint#554: NBSP in prose (%description bodies,
        // Summary: tag lines, %changelog entries) is harmless typesetting,
        // not a syntax hazard; flagging it is a false positive. Code and
        // scriptlet sections keep the warning.
        if self.current_section == "description"
            || self.current_section == "changelog"
            || (self.current_section == "package"
                && tag_named(line, &["Summary"])
                    .is_some_and(|tag| !tag.whitespace_before_qualifier))
        {
            return;
        }
        if let Some(char) = line.find(NBSP) {
            let detail = format!(
                "line {}, char {}",
                pkg.current_linenum.get().unwrap_or(0),
                char
            );
            self.info(out, pkg, Level::Warning, "non-break-space", &[&detail]);
        }
    }

    fn checkline_section(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) -> bool {
        let Some((sec, rest)) = spec_section(line) else {
            return false;
        };
        let sec = sec.to_string();
        self.current_section = sec.clone();
        // A section header ends any comment block above a `Patch:`
        // line: the block never spans sections.
        self.patch_comment_block.clear();
        if sec == "description" {
            self.checkline_translated_description(pkg, out, line);
        }
        *self.section.entry(sec.clone()).or_insert(0) += 1;
        if sec == "package" || sec == "files" {
            // `rest` starts at the separator after the section
            // word (multibyte whitespace included), the text the
            // package-name pattern reads its leading whitespace
            // from.
            let rest = self.filelist_re.replace_all(rest, "");
            self.current_package = self
                .pkgname_re
                .captures(rest.as_ref())
                .ok()
                .flatten()
                .and_then(|caps| caps.get(1))
                .map(|m| m.as_str().to_string());
        }
        true
    }

    /// Upstream rpmlint#2: a `%description -l <lang>` section carries a
    /// translated description, which some distros don't want to ship.
    fn checkline_translated_description(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if let Ok(Some(caps)) = self.description_lang_re.captures(line) {
            let lang = caps.get(1).map(|m| m.as_str()).unwrap_or("");
            self.info(out, pkg, Level::Warning, "translated-description", &[lang]);
        }
    }

    fn checkline_buildroot_usage(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        let in_scriptlet = RPM_SCRIPTLETS.contains(&self.current_section.as_str())
            || self.current_section == "prep"
            || self.current_section == "build";
        if in_scriptlet && contains_buildroot(line, &self.rpm_buildroot_re) {
            // In %build and %prep, a line whose buildroot references all
            // lead assignment values (`DESTDIR=%{buildroot}`,
            // `--prefix=$RPM_BUILD_ROOT/usr`, ...) states the install
            // destination for the build system -- the working idiom of
            // those sections -- and is not charged. Scriptlet sections
            // keep the charge in every form: a scriptlet runs on the
            // installed system, where the buildroot does not exist.
            if (self.current_section == "build" || self.current_section == "prep")
                && buildroot_refs_are_install_assignments(line)
            {
                return;
            }
            let section = format!("%{}", self.current_section);
            let detail = without_newline(line).trim();
            self.info(
                out,
                pkg,
                Level::Error,
                "rpm-buildroot-usage",
                &[&section, detail],
            );
        }
    }

    /// A buildroot write in `%check`: `%check` must never mutate
    /// the buildroot, but a mutating command there with a buildroot
    /// path after it does exactly that. `sed` only counts with `-i` /
    /// `--in-place` between the command and the path.
    fn checkline_buildroot_write_in_check(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section != "check" {
            return;
        }
        // A commented-out line mutates nothing.
        if line.trim_start().starts_with('#') {
            return;
        }
        let Ok(Some(caps)) = self.buildroot_write_re.captures(line) else {
            return;
        };
        let whole = caps.get(0).expect("command match");
        let cmd = caps.name("cmd").map(|m| m.as_str()).unwrap_or("");
        let rest = &line[whole.end()..];
        if !contains_buildroot(rest, &self.rpm_buildroot_re) {
            return;
        }
        if cmd == "sed" {
            // `rpm_buildroot_re` is anchored, so its `find` always
            // starts at 0; the unanchored token arm gives the position
            // of the buildroot reference itself.
            let ref_pos = buildroot_token_re()
                .find(rest)
                .ok()
                .flatten()
                .map(|m| m.start())
                .unwrap_or(rest.len());
            if !self
                .sed_in_place_re
                .is_match(&rest[..ref_pos])
                .unwrap_or(false)
            {
                return;
            }
        }
        let detail = without_newline(line).trim();
        self.info(
            out,
            pkg,
            Level::Error,
            "buildroot-write-in-check",
            &[detail],
        );
    }

    /// An empty/undefined fallback around `%{rust_tier1_arches}`:
    /// `ExclusiveArch: %{rust_tier1_arches}` is meant to be used bare --
    /// wrapping it in an `%if "x%{?rust_tier1_arches}" == "x"` guard (or
    /// a `"%{?rust_tier1_arches}" == ""` one), a `%{defined ...}` /
    /// `%{undefined ...}` test, a `%ifdef` / `%ifndef` test, or an
    /// inline `%{!?rust_tier1_arches:...}` default defeats that. A bare
    /// `%{?rust_tier1_arches:...}` guarded use with no fallback stays
    /// quiet, as does a value comparison against the macro.
    fn checkline_rust_tier1_arches_empty_fallback(
        &self,
        pkg: &SpecPkg,
        out: &mut Filter,
        line: &str,
    ) {
        // A commented-out line and a changelog entry are not a guard or
        // a fallback: changelog text is literal.
        if line.trim_start().starts_with('#') || self.current_section == "changelog" {
            return;
        }
        if self
            .rust_tier1_empty_test_re
            .is_match(line)
            .unwrap_or(false)
            || self
                .rust_tier1_inline_fallback_re
                .is_match(line)
                .unwrap_or(false)
        {
            let detail = without_newline(line).trim();
            self.info(
                out,
                pkg,
                Level::Warning,
                "rust-tier1-arches-empty-fallback",
                &[detail],
            );
        }
    }

    fn checkline_make_check(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.make_check_re.is_match(line).unwrap_or(false)
            && !["check", "changelog", "package", "description"]
                .contains(&self.current_section.as_str())
        {
            self.info(
                out,
                pkg,
                Level::Warning,
                "make-check-outside-check-section",
                &[without_newline(line)],
            );
        }
    }

    /// A known-dead `%configure` flag in `%build`:
    /// `--with-largefile` and `--enable-dependency-tracking` are
    /// no-ops in modern autoconf, so passing them is a reviewer nit.
    /// Fires on the flag itself, wherever in the `%build` section it
    /// sits (a `%configure` line, a direct `./configure` call, or a
    /// backslash-continued argument line). A commented-out line stays
    /// quiet, as do the live counterparts (`--disable-dependency-tracking`,
    /// `--without-largefile`) and any other section.
    fn checkline_dead_configure_flag(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section != "build" {
            return;
        }
        if let Ok(Some(caps)) = self.dead_configure_flag_re.captures(line) {
            let flag = caps.get(1).map(|m| m.as_str()).unwrap_or("");
            self.info(out, pkg, Level::Warning, "dead-configure-flag", &[flag]);
        }
    }

    /// Scan a pending manual-strip continuation, if any, at its
    /// first line under that line's conditional context.
    fn flush_manual_strip(&mut self, pkg: &SpecPkg, out: &mut Filter) {
        if self.strip_join.is_empty() {
            return;
        }
        let pending = std::mem::take(&mut self.strip_join);
        let start = self.strip_join_start.take().unwrap_or(0);
        let cond_empty = self.strip_join_cond_empty;
        self.strip_join_cond_empty = true;
        self.scan_manual_strip_logical(pkg, out, &pending, start, cond_empty);
    }

    /// The net parenthesis change across `text`, skipping a `)`
    /// that ends a `case` pattern (#1675 follow-up): a pattern `)`
    /// closes no subshell, so it must not drain the carried paren
    /// depth -- otherwise a subshell holding a `case` loses the
    /// depth and its `fi` can close an outer `if`. `record_at`
    /// lists byte offsets (ascending) to report the net change
    /// before, so the caller can tell the paren depth at an
    /// `if`/`fi` word; the return is those values plus the total
    /// change. `in_offs` are the
    /// byte offsets of the `in` opening each pattern list in this
    /// statement, in order, if any: a `)` before one still closes
    /// a group (`case $(foo) in`), one at or after it ends a
    /// pattern. The
    /// pattern `)` is the first `)` at pattern position with no
    /// unmatched `(` since the pattern list opened, so `(foo)` and
    /// `$(foo))` still balance. A `)` glued to its pattern word
    /// counts too, so a second pattern still counts when the `;;`
    /// re-arming it was cut away by the statement split. A `;;` or
    /// `;&` outside quotes ends
    /// an arm, so the next pattern re-arms the pattern position;
    /// an `esac` word in command position ends the `case`, unless
    /// it sits inside a `$(...)` -- then it belongs to a case
    /// opened inside that substitution and ends nothing unless it
    /// closes that tracked inner case (#1699, #1702). A `)` glued
    /// to `esac` closes the subshell after the case, never a
    /// pattern. `case_offs` are the byte offsets of the `case`
    /// words in command position in this statement, in order:
    /// the enclosing level's (pattern, arm) state is
    /// saved as it stands at each word, after any outer pattern
    /// on the line has been recorded. A `case` that is the first
    /// command inside a `$(...)` is tracked like any nested case;
    /// a bare `esac` word inside a substitution, with no
    /// case of its own there, still ends nothing. Backslash escapes and
    /// quotes hide their parens the way `split_statements` hides
    /// them; braces are not parens -- an `if` inside a `{ ...; }`
    /// group still pairs with a top-level `fi`.
    fn case_paren_delta(
        &mut self,
        text: &str,
        in_offs: &[usize],
        record_at: &[usize],
        case_offs: &[usize],
    ) -> (Vec<i32>, i32) {
        let b = text.as_bytes();
        let (mut sq, mut dq) = (false, false);
        let mut escaped = false;
        let mut delta: i32 = 0;
        // The net change before each offset in `record_at`, in
        // order; `rec` advances past offsets the `esac` skip jumps
        // over, which is sound because `esac` never moves `delta`.
        let mut recorded: Vec<i32> = Vec::new();
        let mut rec = 0usize;
        // Net counted parens since the pattern list opened (or the
        // statement started): a `)` is a pattern terminator only
        // with nothing unmatched since then.
        let mut local: i32 = 0;
        // Whether a `(` has opened a parenthesised case pattern
        // (`(foo)`) in this statement; its `)` consumes the pattern
        // and opens the arm body.
        let mut pat_open = false;
        // The last non-whitespace byte, for the `esac` command
        // position check below.
        let mut prev_nb: Option<u8> = None;
        // A nested `case` is still unpushed until the scanner
        // reaches its word, and `after_esac_at` is the byte just
        // past the most recent `esac` word.
        let mut case_idx = 0usize;
        let mut in_idx = 0usize;
        let mut after_esac_at: Option<usize> = None;
        let mut i = 0;
        while i < b.len() {
            // A nested `case` saves the enclosing level's state
            // as it stands at the `case` word -- after any outer
            // pattern on this line has been recorded.
            if case_idx < case_offs.len() && case_offs[case_idx] == i {
                // #1702: record how many substitutions were
                // open when this level was pushed, so its
                // `esac` is recognised only inside the same
                // substitution. The save happens even with no
                // case enclosing this one: a case
                // opened as the first command inside `$(...)`
                // saved nothing before, so its `esac` was
                // blocked by the substitution guard and the
                // kind and the paren depth leaked.
                self.strip_case_saved.push((
                    self.strip_case_pat,
                    self.strip_case_arm,
                    self.strip_paren_kinds.iter().filter(|&&k| k).count(),
                ));
                self.strip_case_depth = self.strip_case_depth.saturating_add(1);
                self.strip_case_pat = false;
                self.strip_case_arm = false;
                case_idx += 1;
            }
            if in_idx < in_offs.len() && i >= in_offs[in_idx] {
                // Passed the `in` opening the pattern list: the
                // parens before it belong to the enclosing subshell,
                // not the pattern.
                self.strip_case_pat = true;
                local = 0;
                in_idx += 1;
            }
            while rec < record_at.len() && i >= record_at[rec] {
                recorded.push(delta);
                rec += 1;
            }
            if escaped {
                escaped = false;
                i += 1;
                continue;
            }
            match b[i] {
                b'\\' if !sq => escaped = true,
                b'\'' if !dq => sq = !sq,
                b'"' if !sq => dq = !dq,
                b'(' if !sq && !dq => {
                    // A `(` opening a parenthesised case pattern
                    // (`(foo)`) is the pattern's own opener, not a
                    // subshell: it counts toward neither the carried
                    // paren depth nor the local count, so its `)`
                    // consumes the pattern and opens the arm. A
                    // `$(` (or `$((`) is a command substitution,
                    // not a pattern opener: its `(` counts as a
                    // normal paren so its `)` balances it.
                    let subst = i > 0 && b[i - 1] == b'$';
                    if self.strip_case_pat && local == 0 && !pat_open && !subst {
                        pat_open = true;
                    } else {
                        delta += 1;
                        local += 1;
                        // Remember whether this paren opened a
                        // `$(...)`, so an `esac` later knows
                        // whether it sits inside one.
                        self.strip_paren_kinds.push(subst);
                    }
                }
                b')' if !sq && !dq => {
                    // A `)` ending a case pattern closes no
                    // subshell: one at pattern position, or one
                    // glued to its pattern word (`*)`, `a|b)`).
                    // The glued form still counts when the `;;`
                    // that re-armed the pattern position was cut
                    // away by `split_statements`, since a `)` glued
                    // to a word with nothing unmatched since the
                    // pattern list opened cannot be a subshell
                    // close in valid shell. Consuming the pattern
                    // opens the arm body.
                    let glued = i > 0
                        && !b[i - 1].is_ascii_whitespace()
                        && !matches!(b[i - 1], b';' | b'|' | b'&' | b'(' | b')' | b'{' | b'}');
                    // A `)` glued to an `esac` word is the
                    // subshell close after the case ends, never
                    // a pattern terminator: a pattern
                    // `)` belongs before a command, not after
                    // `esac`.
                    let after_esac = after_esac_at == Some(i);
                    if local == 0
                        && !after_esac
                        && (pat_open || self.strip_case_pat || (glued && self.strip_case_depth > 0))
                    {
                        self.strip_case_pat = false;
                        self.strip_case_arm = true;
                        pat_open = false;
                    } else {
                        delta -= 1;
                        local = (local - 1).max(0);
                        // A real paren close pops the kind
                        // pushed by its opener.
                        self.strip_paren_kinds.pop();
                    }
                }
                b';' if !sq && !dq => {
                    // `;;` or `;&` ends a case arm, so the next
                    // pattern re-arms the pattern position.
                    if self.strip_case_depth > 0
                        && (b.get(i + 1) == Some(&b';') || b.get(i + 1) == Some(&b'&'))
                    {
                        self.strip_case_pat = true;
                        self.strip_case_arm = false;
                    }
                }
                b'e' if !sq
                    && !dq
                    && b[i..].starts_with(b"esac")
                    // An `esac` inside a `$(...)` belongs to a
                    // case opened inside that substitution, not
                    // the enclosing one: it must not
                    // close the outer case or restore its state --
                    // unless it closes the tracked inner case
                    // opened inside the same substitution.
                    && (!self.strip_paren_kinds.iter().any(|&k| k)
                        || self.strip_case_saved.last().is_some_and(|&(_, _, depth)| {
                            depth == self.strip_paren_kinds.iter().filter(|&&k| k).count()
                        }))
                    && matches!(
                        b.get(i + 4),
                        None | Some(b' ')
                            | Some(b'\t')
                            | Some(b';')
                            | Some(b'|')
                            | Some(b'&')
                            | Some(b'(')
                            | Some(b')')
                            | Some(b'{')
                            | Some(b'}')
                    )
                    && matches!(
                        prev_nb,
                        None | Some(b';')
                            | Some(b'|')
                            | Some(b'&')
                            | Some(b'(')
                            | Some(b')')
                            | Some(b'{')
                            | Some(b'}')
                    ) =>
                {
                    // An `esac` word in command position ends the
                    // `case` (`echo esac` is an argument, not the end
                    // of a `case`).
                    self.strip_case_depth = self.strip_case_depth.saturating_sub(1);
                    // Restore the enclosing `case` level's state
                    // (a nested `case` saved it on open); with no
                    // enclosing level the pattern/arm state ends.
                    if let Some((pat, arm, _)) = self.strip_case_saved.pop() {
                        self.strip_case_pat = pat;
                        self.strip_case_arm = arm;
                    } else {
                        self.strip_case_pat = false;
                        self.strip_case_arm = false;
                    }
                    prev_nb = Some(b'c');
                    i += 4;
                    // A `)` at this byte is the subshell close
                    // after the case, not a pattern terminator.
                    after_esac_at = Some(i);
                    continue;
                }
                _ => {}
            }
            if !b[i].is_ascii_whitespace() {
                prev_nb = Some(b[i]);
            }
            i += 1;
        }
        (recorded, delta)
    }

    /// #1650: a manual `strip` in `%install` fights the build's own
    /// stripping -- rpm strips the installed binaries and splits the
    /// debug info into `-debuginfo` itself -- and is a reviewer
    /// finding. Only an unconditional strip of an installed file
    /// fires: a strip inside an rpm conditional (`%if`-family, via
    /// shell conditional arm (`if`/`then`/`fi`,
    /// tracked across lines in `strip_if_depth`, with the
    /// open-subshell depth carried alongside in
    /// `strip_paren_depth`) is a deliberate scoped choice the
    /// checker does not second-guess, a
    /// here-document body is content rather than a command, and an
    /// invocation that strips nothing in place (`-o`/`--output-file`,
    /// `--version`/`--help`/`--info`, including abbreviations unique
    /// among those long options) is not a manual
    /// strip of the installed file. A bare `--only-keep-debug` still
    /// strips in place, so it fires. A bare `strip` with no file
    /// argument fires too: it dumps its usage and breaks the build
    /// (cyrus-sasl). The strip need not sit at command position:
    /// `find -exec strip`, `xargs strip`, `llvm-strip`/`eu-strip`,
    /// `$(strip ...)` and backtick `` `strip ...` ``, `command
    /// strip`, a `while`/`until` condition and `env -i strip` all
    /// count. A backslash-continued command is judged as one
    /// logical line. One finding per line, at the first unconditional
    /// strip on it.
    /// paren depth: an `if`/`fi` at paren depth 0 moves the
    /// top-level depth, one inside open parens moves a separate
    /// subshell-`if` depth instead, so a subshell `if` split
    /// across lines neither leaks its arm nor lets its `fi` close
    /// an outer `if` -- while a strip with no `if` covering it
    /// still fires even inside the parens. A strip in a `case`
    /// arm body stays quiet like one in an `if` arm. A `)` ending
    /// a `case` pattern closes no subshell, so it must not drain
    /// the carried paren depth.
    fn checkline_manual_strip(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section != "install" {
            // A continuation left open at the section end: scan
            // what was collected rather than drop it.
            self.flush_manual_strip(pkg, out);
            self.strip_if_depth = 0;
            self.strip_heredocs.clear();
            self.strip_paren_depth = 0;
            self.strip_subshell_if_depth = 0;
            self.strip_case_depth = 0;
            self.strip_case_pat = false;
            self.strip_case_arm = false;
            self.strip_case_saved.clear();
            self.strip_paren_kinds.clear();
            return;
        }
        // A here-document body is content, not a command: only its
        // terminator line ends the body. The terminator is the
        // front of the queue: one line can open several heredocs
        // (`cat <<A <<B`), whose bodies follow in order.
        if !self.strip_heredocs.is_empty() {
            if without_newline(line).trim() == self.strip_heredocs[0] {
                self.strip_heredocs.remove(0);
            }
            return;
        }
        // An rpm conditional line is not shell: it cannot
        // continue the pending command, so the join ends before
        // it -- judged under the context of its first line, not
        // the conditional's. (Word list mirrors
        // `checkline_cond_stack`.)
        if !self.strip_join.is_empty()
            && matches!(
                line.split_whitespace().next().unwrap_or(""),
                "%if"
                    | "%ifarch"
                    | "%ifnarch"
                    | "%ifos"
                    | "%ifnos"
                    | "%ifdef"
                    | "%ifndef"
                    | "%ifexpr"
                    | "%elif"
                    | "%elifarch"
                    | "%elifnarch"
                    | "%elifos"
                    | "%elifnos"
                    | "%else"
                    | "%endif"
            )
        {
            self.flush_manual_strip(pkg, out);
            return;
        }
        // A trailing backslash joins the next physical line into
        // this command; scan the logical line once it is complete
        // (mirrors the `license_install_join` pattern).
        let joined = !self.strip_join.is_empty();
        let mut logical = std::mem::take(&mut self.strip_join);
        let line = line.strip_suffix('\n').unwrap_or(line);
        let line = line.strip_suffix('\r').unwrap_or(line);
        logical.push_str(line);
        let trailing = logical.bytes().rev().take_while(|b| *b == b'\\').count();
        if trailing % 2 == 1 {
            logical.pop();
            if !joined {
                // The finding belongs to this first physical
                // line, under the conditional context of this
                // line.
                self.strip_join_start = Some(pkg.current_linenum.get().unwrap_or(0));
                self.strip_join_cond_empty = self.cond_stack.is_empty();
            }
            self.strip_join = logical;
            return;
        }
        let start = self
            .strip_join_start
            .take()
            .unwrap_or_else(|| pkg.current_linenum.get().unwrap_or(0));
        let cond_empty = if joined {
            self.strip_join_cond_empty
        } else {
            self.cond_stack.is_empty()
        };
        self.strip_join_cond_empty = true;
        self.scan_manual_strip_logical(pkg, out, &logical, start, cond_empty);
    }

    /// Judge one complete logical `%install` line for a manual
    /// strip. The shell-`if` bookkeeping always runs -- even on a
    /// line an rpm conditional quiets -- so an `if` opened inside
    /// `%if...%endif` and closed outside it cannot desync
    /// `strip_if_depth`; only the firing itself is suppressed
    /// while `cond_stack` is non-empty. The finding is
    /// reported at `start_linenum` -- the logical line's first
    /// physical line -- under `cond_empty`, the conditional
    /// context of that first line: a join flushed at a section
    /// end or an rpm conditional still belongs to where the
    /// command started.
    fn scan_manual_strip_logical(
        &mut self,
        pkg: &SpecPkg,
        out: &mut Filter,
        logical: &str,
        start_linenum: u32,
        cond_empty: bool,
    ) {
        let code = match comment_start_pos(logical) {
            Some(pos) => &logical[..pos],
            None => logical,
        };
        let mut depth = self.strip_if_depth;
        let mut paren = self.strip_paren_depth;
        let mut sub_if = self.strip_subshell_if_depth;
        let mut fired = false;
        for stmt in split_statements(code, paren) {
            // #1675: the paren depth that matters is
            // the depth at each `if`/`fi` word, not at the
            // statement's start -- a `)` closing a prior-line
            // subshell frees a top-level `if` on the same line,
            // and an `if` after a leading `(` opens the
            // subshell-`if` depth instead. Only the `if`/`fi`
            // scoping depends on the paren depth: a strip fires
            // unless an `if` arm covers it at either level or a
            // `case` arm covers it.
            //
            // #1675 (follow-up): a `case` opens a pattern list at
            // its `in`, and a `)` ending a pattern closes no
            // subshell -- track the `case` so the pattern `)` does
            // not drain the carried paren depth. A `case` sharing
            // its statement with the outer pattern (`*) case ...`)
            // still opens tracking: the pattern word is skipped
            // when looking for the command word.
            // A `case` in command position anywhere in the
            // statement opens a pattern list -- the first command
            // word alone misses one buried after a `;` (which
            // `split_statements` does not cut while parens are
            // open), and its pattern `)` then drains the paren
            // depth. More than one `case` can share a statement:
            // each opens its own pattern list.
            let case_offs = manual_strip_cases(&stmt.text, self.strip_case_pat);
            let mut in_offs = Vec::new();
            if !case_offs.is_empty() {
                // The nested `case` saves the enclosing level's
                // (pattern, arm) state inside `case_paren_delta`,
                // at the `case` word itself -- after any outer
                // pattern on this line has been recorded:
                // saving here captured the pre-pattern state, so
                // the inner `esac` restored a pattern position
                // and the outer-arm strip fired falsely.
                for (idx, &off) in case_offs.iter().enumerate() {
                    // The `in` opening this case's pattern list
                    // must come before the next `case` word: a
                    // case with no `in` on this statement must
                    // not claim the next case's `in`.
                    let next = case_offs.get(idx + 1).copied().unwrap_or(usize::MAX);
                    if let Some((coff, depth)) = word_offset(&stmt.text, "case", off, None)
                        && coff < next
                        && let Some((ioff, _)) =
                            word_offset(&stmt.text, "in", coff + 4, Some(depth))
                        && ioff < next
                    {
                        in_offs.push(ioff);
                    }
                }
            } else if let Some("in") = strip_command_word(&stmt.text, self.strip_case_pat)
                && self.strip_case_depth > 0
                && !self.strip_case_pat
            {
                self.strip_case_pat = true;
            }
            let if_fi = manual_strip_keywords(&stmt.text, self.strip_case_pat);
            let ats: Vec<usize> = if_fi.iter().map(|(off, _)| *off).collect();
            // The arm state the strip in this statement is judged
            // under is the state on entry: a `;;` sharing the
            // statement ends the arm only after the strip.
            let case_arm = self.strip_case_arm;
            let (at_deltas, total) = self.case_paren_delta(&stmt.text, &in_offs, &ats, &case_offs);
            // The strip in an `if` condition itself runs
            // unconditionally, so it is judged here, before any
            // `if` in the statement opens a depth; the arm the
            // `if` opens starts after `then`. A `fi` statement
            // never carries a strip of its own.
            if effective_keyword(&stmt.text).as_deref() != Some("fi")
                && !fired
                && depth == 0
                && sub_if == 0
                && !case_arm
                && (strip_use_of(&stmt.text) == Some(StripUse::Manual)
                    || subst_strip_use(&stmt.text) == Some(StripUse::Manual))
            {
                fired = true;
            }
            for ((_, is_if), at_delta) in if_fi.iter().zip(at_deltas.iter()) {
                let at_kw = (paren + *at_delta).max(0);
                if *is_if {
                    if at_kw == 0 {
                        depth = depth.saturating_add(1);
                    } else {
                        sub_if = sub_if.saturating_add(1);
                    }
                } else if at_kw == 0 {
                    depth = depth.saturating_sub(1);
                } else {
                    sub_if = sub_if.saturating_sub(1);
                }
            }
            paren = (paren + total).max(0);
            if paren == 0 {
                // An `if` opened inside parens must close before
                // the parens do; anything left over is malformed
                // shell and must not quiet later lines.
                sub_if = 0;
            }
        }
        self.strip_if_depth = depth;
        self.strip_paren_depth = paren;
        self.strip_subshell_if_depth = sub_if;
        // A here-document opened on this line starts after it.
        self.strip_heredocs.extend(heredoc_delimiters(code));
        if fired && cond_empty {
            // The finding belongs to the logical line's first
            // physical line, not the line that completed it.
            let saved_linenum = pkg.current_linenum.get();
            pkg.current_linenum.set(Some(start_linenum));
            self.info(
                out,
                pkg,
                Level::Warning,
                "manual-strip-in-install",
                &[logical.trim()],
            );
            pkg.current_linenum.set(saved_linenum);
        }
    }

    fn checkline_setup(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.setup_re.is_match(line).unwrap_or(false) {
            if self.current_section != "prep" {
                self.info(out, pkg, Level::Warning, "setup-not-in-prep", &[]);
            }
            return;
        }
        if let Ok(Some(caps)) = self.autosetup_re.captures(line) {
            let args = caps.get(1).map(|m| m.as_str()).unwrap_or("");
            if !self.autosetup_n_re.is_match(args).unwrap_or(false) {
                self.patches_auto_applied = true;
            }
            if self.current_section != "prep" {
                self.info(out, pkg, Level::Warning, "%autosetup-not-in-prep", &[]);
            }
        }
    }

    fn checkline_autopatch(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.autopatch_re.is_match(line).unwrap_or(false) {
            self.patches_auto_applied = true;
            if self.current_section != "prep" {
                self.info(out, pkg, Level::Warning, "%autopatch-not-in-prep", &[]);
            }
        }
    }

    fn checkline_patch_applying_macros(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        // Upstream rpmlint#1074: wrapper macros like Fedora's %forgeautosetup
        // apply patches just like %autosetup does. The list lives in the
        // config (PatchApplyingMacros) so distros can extend it; %autosetup
        // and %autopatch keep their dedicated handling above.
        let stripped = line.trim_start();
        let Some(rest) = stripped.strip_prefix('%') else {
            return;
        };
        for name in &self.patch_applying_macros {
            // An empty name would match a bare "%" line and wrongly quiet
            // patch-not-applied; skip it.
            if name.is_empty() {
                continue;
            }
            if let Some(after) = rest.strip_prefix(name.as_str())
                && (after.is_empty() || after.starts_with(char::is_whitespace))
            {
                // Mirror %autosetup: -N means the patches are NOT applied.
                let applies = !self.autosetup_n_re.is_match(after).unwrap_or(false);
                let not_in_prep = self.current_section != "prep";
                let name = name.clone();
                if applies {
                    self.patches_auto_applied = true;
                }
                if not_in_prep {
                    self.info(
                        out,
                        pkg,
                        Level::Warning,
                        &format!("%{name}-not-in-prep"),
                        &[],
                    );
                }
                return;
            }
        }
    }

    fn checkline_applied_patch(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if let Ok(Some(caps)) = self.applied_patch_re.captures(line) {
            // rpm 4.20 doesn't support %patchN anymore.
            if self.applied_patch_rpm420_re.is_match(line).unwrap_or(false) {
                self.info(out, pkg, Level::Error, "patch-macro-old-format", &[]);
            }
            let pnum: i64 = caps
                .get(1)
                .map(|m| m.as_str())
                .filter(|s| !s.is_empty())
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
            let mut pnums = Vec::new();
            let mut iter = self.applied_patch_p_re.captures_iter(line);
            while let Some(Ok(caps)) = iter.next() {
                if let Some(m) = caps.get(1)
                    && let Ok(n) = m.as_str().parse::<i64>()
                {
                    pnums.push(n);
                }
            }
            if pnums.is_empty() {
                pnums.push(pnum);
            }
            for pnum in pnums {
                self.applied_patches.push(pnum);
            }
            return;
        }
        if let Ok(Some(caps)) = self.applied_patch_pipe_re.captures(line) {
            let pnum: i64 = caps
                .get(1)
                .and_then(|m| m.as_str().parse().ok())
                .unwrap_or(0);
            self.applied_patches.push(pnum);
            return;
        }
        if let Ok(Some(caps)) = self.applied_patch_i_re.captures(line) {
            let pnum: i64 = caps
                .get(1)
                .and_then(|m| m.as_str().parse().ok())
                .unwrap_or(0);
            self.applied_patches.push(pnum);
        }
    }
}

impl SpecCheck {
    fn checkline_package(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section != "package" {
            return;
        }
        // The `#` comment block above a `Patch:` line, for `patch-tag`:
        // comment lines accumulate, a blank line or a conditional
        // around the `Patch:` line leaves the block alone, any other
        // line ends it -- and a `Patch:` line is judged against the
        // block before it ends.
        let trimmed = line.trim_start();
        if trimmed.starts_with('#') {
            self.patch_comment_block.push(line.to_string());
        } else if patch_is_conditional_line(line)
            || trimmed.is_empty()
            || patch_is_define_line(line)
        {
            // Leave the block alone.
        } else {
            self.checkline_package_patch(pkg, out, line);
            self.patch_comment_block.clear();
        }
        self.checkline_package_obsolete_tags(pkg, out, line);
        self.note_buildrequires_gcc_cxx_kf6(pkg, line);
        self.checkline_package_buildarch(pkg, out, line);
        self.checkline_package_identity_tags(pkg, out, line);
        self.checkline_package_suse_prefix(pkg, out, line);
        self.checkline_package_sle_version(pkg, out, line);
        self.checkline_package_prereq(pkg, out, line);
        self.checkline_package_buildprereq(pkg, out, line);
        self.checkline_package_requires(pkg, out, line);
        self.checkline_package_requires_post(pkg, out, line);
        self.checkline_package_provides(pkg, out, line);
        self.checkline_package_obsoletes(pkg, out, line);
        self.checkline_package_conflicts(pkg, out, line);
        self.checkline_forbidden_controlchars(pkg, out, line);
        self.check_suse_update_desktop_file(pkg, out, line);
    }

    fn checkline_package_patch(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        // The reference grammar: a `Patch`/`PatchN` tag at column
        // zero with a non-empty value. A macro-numbered tag
        // (`Patch%{n}:`) carries no judged number here, as before.
        let Some(tag) = parse_tag_line(line) else {
            return;
        };
        if tag.indent != 0
            || !tag.name_is("Patch")
            || tag.qualifier.is_some()
            || tag.value.is_empty()
        {
            return;
        }
        let num = match tag.number {
            TagNumber::Bare => "",
            TagNumber::Numbered(digits) => digits,
            TagNumber::Macro => return,
        };
        let pnum: i64 = num.parse().unwrap_or(0);
        let rest = tag.value;
        let pfile = rest.to_string();
        self.patches.insert(pnum, pfile);
        let Some(value) = rest.split_whitespace().next() else {
            return;
        };
        let tag = if num.is_empty() {
            "Patch:".to_string()
        } else {
            format!("Patch{num}:")
        };
        // `patch-version-macro`: the file name carrying `%{version}`,
        // through a `%define`, but never `version` itself. The version
        // may sit in a directory component, not the file name: judge
        // the whole expanded value, and name the part that carries it.
        // A version in a URL's path or host does not rename the
        // downloaded file -- the version-in-URL-path form is the
        // standard convention, as for `Source:` URLs -- so a URL
        // value is judged on its base name only.
        let expanded = expand_patch_macros(value, &self.sc_defines);
        let file = patch_base_name(&expanded).to_string();
        // URL-ness is judged on the expanded value through the shared
        // parser: a macro-built URL (`%define dl https://example.com` +
        // `%{dl}/v%{version}/...`) carries no `://` in the raw value,
        // but the version in its path still does not rename the
        // downloaded file. A bare `contains("://")` would let a nested
        // URL in the query supply the separator
        // (`https:example.com/?next=https://…`), misjudging a malformed
        // value as a URL and silencing the finding.
        let is_url = !matches!(url_shape(&expanded), UrlShape::NotAUrl);
        let versioned = if has_version_macro(&file) {
            Some(file.clone())
        } else if !is_url && has_version_macro(&expanded) {
            Some(expanded)
        } else {
            None
        };
        if let Some(versioned) = versioned {
            self.info(
                out,
                pkg,
                Level::Error,
                "patch-version-macro",
                &[&tag, &versioned],
            );
        }
        // `patch-tag`: the `PATCH-*` tag above the line.
        let mut names = std::collections::HashSet::new();
        names.insert(patch_base_name(value).to_string());
        names.insert(file.clone());
        // A tag names the file as it sits on disk, with the concrete
        // version (`fix-1.2.3.patch` for `fix-%{version}.patch`): the
        // macro form alone leaves every version-macro patch drawing a
        // `patch-tag` warning no correct comment can satisfy. The
        // version is only known from `Version:` lines above the
        // `Patch:` line, like a `%define` below it.
        if let Some(version) = &self.sc_version {
            names.insert(patch_substitute_version(&file, version));
        }
        if let Some(why) = patch_tag_verdict(&self.patch_comment_block, &names, &file) {
            self.info(out, pkg, Level::Warning, "patch-tag", &[&tag, &why]);
        }
    }

    fn checkline_package_obsolete_tags(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if let Some(tag) = tag_named(line, &["Serial", "Copyright"])
            && tag.indent == 0
            && tag.qualifier.is_none()
            && !tag.value.is_empty()
        {
            self.info(out, pkg, Level::Warning, "obsolete-tag", &[tag.value]);
        }
    }

    fn checkline_package_buildarch(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if let Some(tag) = tag_named(line, &["BuildArch", "BuildArchitectures"])
            && tag.indent == 0
            && tag.qualifier.is_none()
            && !tag.value.is_empty()
        {
            let raw = tag.value;
            // #1600: a trailing backslash is a line-continuation marker when
            // the tag sits inside a multi-line macro; strip one before
            // comparing so `BuildArch: noarch \` is not reported.
            let arch = raw.strip_suffix('\\').unwrap_or(raw).trim();
            if arch != "noarch" {
                self.info(
                    out,
                    pkg,
                    Level::Error,
                    "buildarch-instead-of-exclusivearch-tag",
                    &[raw],
                );
            } else {
                self.package_noarch
                    .entry(self.current_package.clone())
                    .or_default()
                    .push(self.cond_stack.clone());
            }
        }
    }

    /// Record a `BuildRequires:` line carrying an exact `gcc-c++` or
    /// `kf6-extra-cmake-modules` dep, with its conditional
    /// context, for the deferred redundancy check. The dep name is
    /// compared exactly, so `gcc13-c++` never matches; a versioned
    /// `gcc-c++ >= 13` is not recorded either, since the version pin
    /// is stronger than what `kf6-extra-cmake-modules` provides.
    fn note_buildrequires_gcc_cxx_kf6(&mut self, pkg: &SpecPkg, line: &str) {
        let Some(tag) = tag_named(line, &["BuildRequires"]) else {
            return;
        };
        if tag.indent != 0
            || tag.qualifier.is_some_and(str::is_empty)
            || tag.whitespace_before_qualifier
            || tag.whitespace_before_colon
        {
            return;
        }
        let raw = tag.value;
        let lineno = pkg.current_linenum.get().unwrap_or(0);
        for (name, version) in parse_deps(raw) {
            if name == "gcc-c++" && version.is_none() {
                self.gcc_cxx_brs.push((lineno, self.cond_stack.clone()));
            } else if name == "kf6-extra-cmake-modules" {
                self.kf6_ecm_brs.push(self.cond_stack.clone());
            }
        }
    }

    /// `hardcoded-vendor-tag` / `hardcoded-packager-tag` /
    /// `hardcoded-distribution-tag`: under the SUSE flavors the
    /// build system sets that identity for the target product, so a
    /// literal preamble value misbrands or misattributes rebuilds and
    /// errors. Plain detection on the preamble line, like the
    /// neighbouring tag checks: an empty value and a macro-valued tag
    /// (`Vendor: %{vendor}`) stay quiet; conditional branches and
    /// macro definitions are not evaluated. Outside the SUSE flavors
    /// the pre-existing behaviour is preserved: no Vendor/Distribution
    /// finding, and `hardcoded-packager-tag` at Warning on an
    /// unindented line, macro-valued or not.
    fn checkline_package_identity_tags(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        // An identity tag with a non-empty, unqualified value;
        // indentation is the one guard that differs per flavour.
        let identity_value = |name: &str| {
            tag_named(line, &[name])
                .and_then(|tag| (tag.qualifier.is_none() && !tag.value.is_empty()).then_some(tag))
        };
        if !self.suse_flavor {
            if let Some(tag) = identity_value("Packager")
                && tag.indent == 0
            {
                self.info(
                    out,
                    pkg,
                    Level::Warning,
                    "hardcoded-packager-tag",
                    &[tag.value],
                );
            }
            return;
        }
        // Literal emission sites, one per tag: the severity
        // inventory derivation reads the tag off the `info` call,
        // so a loop over (name, check) pairs would drop all three
        // tags from the derived inventory.
        if let Some(tag) = identity_value("Vendor")
            && !tag.value.starts_with('%')
        {
            self.info(out, pkg, Level::Error, "hardcoded-vendor-tag", &[tag.value]);
        }
        if let Some(tag) = identity_value("Packager")
            && !tag.value.starts_with('%')
        {
            self.info(
                out,
                pkg,
                Level::Error,
                "hardcoded-packager-tag",
                &[tag.value],
            );
        }
        if let Some(tag) = identity_value("Distribution")
            && !tag.value.starts_with('%')
        {
            self.info(
                out,
                pkg,
                Level::Error,
                "hardcoded-distribution-tag",
                &[tag.value],
            );
        }
    }

    fn checkline_package_suse_prefix(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        let Ok(Some(caps)) = self.suse_version_re.captures(line) else {
            return;
        };
        let version: i64 = caps
            .name("version")
            .and_then(|m| m.as_str().parse().ok())
            .unwrap_or(0);
        let detail = version.to_string();
        // 1320 is openSUSE 13.2 only: no SLE product shares the number,
        // while 1315 stays quiet (shared with SLE 12) and 1500+ stays
        // quiet (shared with SLE 15).
        if version > 0 && (version < 1315 || version == 1320) {
            self.info(
                out,
                pkg,
                Level::Error,
                "obsolete-suse-version-check",
                &[&detail],
            );
        } else if version > 1699 {
            self.info(
                out,
                pkg,
                Level::Error,
                "invalid-suse-version-check",
                &[&detail],
            );
        }
        // A bare `>` guard against the current series excludes the
        // named release itself: `%if %{suse_version} > 1600` is false
        // on 16.0, so the guarded code never applies there. Thresholds
        // at or below the SLE 15 boundary stay quiet: `> 1500` is the
        // legitimate SLE 15 split while SLE 15 is still supported, and
        // ancient thresholds are the obsolete check above. A
        // commented-out guard is not a guard. A compound line fires
        // once, naming the first suspect comparison.
        if !line.trim_start().starts_with('#') {
            let suspect = self
                .suse_version_re
                .captures_iter(line)
                .filter_map(Result::ok)
                .find(|caps| {
                    caps.name("op").map(|m| m.as_str()) == Some(">")
                        && caps
                            .name("version")
                            .and_then(|m| m.as_str().parse::<i64>().ok())
                            .is_some_and(|v| (1600..=1699).contains(&v))
                });
            if let Some(caps) = suspect {
                let gt_detail = format!(
                    "> {}",
                    caps.name("version").map(|m| m.as_str()).unwrap_or("")
                );
                self.info(
                    out,
                    pkg,
                    Level::Warning,
                    "suse-version-gt-guard",
                    &[&gt_detail],
                );
            }
        }
    }

    fn checkline_package_sle_version(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        // A commented-out guard is not a guard.
        if line.trim_start().starts_with('#') {
            return;
        }
        if let Ok(Some(caps)) = self.sle_version_re.captures(line) {
            // The detail is the matched version string: the parse
            // round-trip only normalised leading zeros, and collapsed
            // absurd digit strings to `0` on `i64` overflow.
            let detail = caps.name("version").map(|m| m.as_str()).unwrap_or("");
            // Every `%sle_version` / `%sles_version` comparison is an
            // audit flag, not a verdict on the version: unlike
            // `suse_version` there is no obsolete/invalid boundary to
            // draw, so the finding asks a human to check whether the
            // guarded code is still needed and the version still right.
            self.info(out, pkg, Level::Warning, "sle-version-check", &[detail]);
            // A bare `>` guard excludes the named release itself:
            // `%if %{sle_version} > 15` is false on SLE 15, so the
            // guarded code never applies there.
            if caps.name("op").map(|m| m.as_str()) == Some(">") {
                let gt_detail = format!("> {detail}");
                self.info(
                    out,
                    pkg,
                    Level::Warning,
                    "suse-version-gt-guard",
                    &[&gt_detail],
                );
            }
        }
    }

    fn checkline_package_prereq(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if let Some(tag) = tag_named(line, &["PreReq"])
            && tag.indent == 0
            && !tag.whitespace_before_qualifier
            && !tag.value.is_empty()
        {
            self.info(out, pkg, Level::Warning, "prereq-use", &[tag.value]);
        }
    }

    fn checkline_package_buildprereq(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if let Some(tag) = tag_named(line, &["BuildPreReq"])
            && tag.indent == 0
            && tag.qualifier.is_none()
            && !tag.value.is_empty()
        {
            self.info(out, pkg, Level::Error, "buildprereq-use", &[tag.value]);
        }
    }

    /// Shared body of the `Requires:`/`Provides:`/`Obsoletes:`/`Conflicts:`
    /// line checks: `forbidden-controlchar-found` plus
    /// `comparison-operator-in-deptoken`.
    fn checkline_dep_list(&self, pkg: &SpecPkg, out: &mut Filter, tag: &str, raw: &str) {
        // Perf: most dep lines are plain names with no comparison operators.
        // Probe the raw string first so the `parse_deps` allocation is
        // skipped when no `comparison-operator-in-deptoken` finding can fire
        // (a token match implies a raw-string match). The
        // forbidden-controlchar check only ever examines the first token,
        // so it keeps a cheap probe of its own.
        if self.compop_re.is_match(raw).unwrap_or(false) {
            let deps = parse_deps(raw);
            if let Some(token) = has_forbidden_controlchars_deps(&deps) {
                let detail = format!("{tag}: {token}");
                self.info(
                    out,
                    pkg,
                    Level::Error,
                    "forbidden-controlchar-found",
                    &[&detail],
                );
            }
            for (dep, version) in &deps {
                // Rich expressions contain comparison operators as syntax
                // (`>=` in `(baz >= 1.0 with baz < 2.0)`); the regex would
                // false-positive on them, so they are skipped.
                if version.is_none()
                    && !is_rich_dep_expr(dep)
                    && !is_parenthesized_versioned(dep)
                    && self.compop_re.is_match(dep).unwrap_or(false)
                {
                    self.info(
                        out,
                        pkg,
                        Level::Warning,
                        "comparison-operator-in-deptoken",
                        &[dep],
                    );
                }
            }
        } else if let Some(token) = first_dep_token(raw).and_then(has_forbidden_controlchars) {
            let detail = format!("{tag}: {token}");
            self.info(
                out,
                pkg,
                Level::Error,
                "forbidden-controlchar-found",
                &[&detail],
            );
        }
    }

    fn checkline_package_requires(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        // The reference grammar: the `Req`/`Requires` family with
        // optional `Build`/`Pre` prefixes, an optional non-empty
        // qualifier, anchored at column zero, no whitespace
        // before the qualifier or the colon.
        if let Some(tag) = tag_named(
            line,
            &[
                "Req",
                "Requires",
                "PreReq",
                "PreRequires",
                "BuildReq",
                "BuildRequires",
                "BuildPreReq",
                "BuildPreRequires",
            ],
        ) && tag.indent == 0
            && tag.qualifier.is_none_or(|q| !q.is_empty())
            && !tag.whitespace_before_qualifier
            && !tag.whitespace_before_colon
        {
            self.checkline_dep_list(pkg, out, "Requires", tag.value);
        }
    }

    /// `update-desktop-files` in `Requires(post)`: the tool
    /// belongs in `%post`, not in a post dependency. A plain
    /// `Requires:` or `Requires(pre):` stays quiet, as does a
    /// `Requires(post):` naming anything else -- or naming the tool
    /// only in an inline comment. The rich-dependency
    /// spelling `(update-desktop-files or ...)` fires too.
    fn checkline_package_requires_post(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        // Quote-aware `#` detection: a name mentioned only in
        // an inline comment is not a dependency.
        let line = match comment_start_pos(line) {
            Some(pos) => &line[..pos],
            None => line,
        };
        let Some(tag) = tag_named(line, &["Requires"]) else {
            return;
        };
        if tag.indent != 0 || tag.whitespace_before_qualifier {
            return;
        }
        let Some(qualifiers) = tag.qualifier else {
            return;
        };
        if !qualifiers
            .split(',')
            .any(|q| q.trim().eq_ignore_ascii_case("post"))
        {
            return;
        }
        let value = tag.value;
        // `parse_deps` keeps a `(...)` rich expression whole as one
        // token, so a plain name comparison misses the rich-dependency
        // spelling; match against the leaves of the expression instead,
        // which name every plain dependency it references (the same
        // match branding_policy and python use for rich deps). A plain
        // name parses to a single-leaf `Simple`, so this covers both
        // forms.
        if parse_deps(value).iter().any(|(dep, _)| {
            parse_dep_expr(dep)
                .leaves()
                .iter()
                .any(|leaf| leaf.name.eq_ignore_ascii_case("update-desktop-files"))
        }) {
            self.info(
                out,
                pkg,
                Level::Warning,
                "update-desktop-files-in-requires-post",
                &[without_newline(line)],
            );
        }
    }

    fn checkline_package_provides(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if let Some(tag) = tag_named(line, &["Provides"])
            && tag.indent == 0
            && tag.qualifier.is_none_or(|q| !q.is_empty())
            && !tag.whitespace_before_qualifier
            && !tag.whitespace_before_colon
        {
            self.checkline_dep_list(pkg, out, "Provides", tag.value);
        }
    }

    fn checkline_package_obsoletes(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if let Some(tag) = tag_named(line, &["Obsoletes"])
            && tag.indent == 0
            && tag.qualifier.is_none()
            && !tag.whitespace_before_colon
        {
            self.checkline_dep_list(pkg, out, "Obsoletes", tag.value);
        }
    }

    fn checkline_package_conflicts(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if let Some(tag) = tag_named(line, &["Conflicts", "BuildConflicts"])
            && tag.indent == 0
            && tag.qualifier.is_none()
            && !tag.whitespace_before_colon
        {
            self.checkline_dep_list(pkg, out, "Conflicts", tag.value);
        }
    }
}

impl SpecCheck {
    /// Note a `# Copyright` comment line, for the whole-spec
    /// presence check flushed at the end of the run. The obsolete
    /// `Copyright:` tag does not count -- only the comment form, and
    /// only the whole word: `# Copyrighted` is not a copyright
    /// notice.
    fn checkline_copyright_comment(&mut self, line: &str) {
        if self.copyright_comment_seen {
            return;
        }
        let stripped = line.trim_start();
        let Some(after_hash) = stripped.strip_prefix('#') else {
            return;
        };
        let rest = after_hash.trim_start();
        let Some(after_word) = rest.strip_prefix("Copyright") else {
            return;
        };
        if after_word
            .chars()
            .next()
            .is_none_or(|c| !c.is_alphanumeric())
        {
            self.copyright_comment_seen = true;
        }
    }

    fn checkline_changelog(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section == "changelog" {
            if let Some(token) = has_forbidden_controlchars(line) {
                let detail = format!("%changelog: {token}");
                self.info(
                    out,
                    pkg,
                    Level::Error,
                    "forbidden-controlchar-found",
                    &[&detail],
                );
            }
            if let Ok(matches) = self.macro_re.find_iter(line).collect::<Result<Vec<_>, _>>() {
                for m in matches {
                    let mt = m.as_str();
                    let percents = mt.chars().take_while(|&c| c == '%').count();
                    if percents % 2 == 1 && mt != "%autochangelog" && mt != "%{autochangelog}" {
                        self.info(out, pkg, Level::Warning, "macro-in-%changelog", &[mt]);
                    }
                }
            }
        } else {
            if !self.depscript_override {
                self.depscript_override =
                    self.depscript_override_re.is_match(line).unwrap_or(false);
            }
            if !self.depgen_disabled {
                self.depgen_disabled = self.depgen_disable_re.is_match(line).unwrap_or(false);
            }
            if !self.patch_fuzz_override {
                self.patch_fuzz_override =
                    self.patch_fuzz_override_re.is_match(line).unwrap_or(false);
            }
        }
    }

    /// Track the `%if`-family nesting of the raw-line walk: one
    /// `CondFrame` per enclosing directive. A directive spelled in a
    /// comment never reaches here as one (its first word starts with
    /// `#`); a directive inside a macro body or a text section is
    /// tracked like any other line, the same exposure the reference's
    /// own line walk has.
    fn checkline_cond_stack(&mut self, line: &str) {
        let trimmed = line.trim();
        let first_word = trimmed.split_whitespace().next().unwrap_or("");
        match first_word {
            "%if" | "%ifarch" | "%ifnarch" | "%ifos" | "%ifnos" | "%ifdef" | "%ifndef"
            | "%ifexpr" => {
                self.cond_next_construct += 1;
                let text = trimmed.split_whitespace().collect::<Vec<_>>().join(" ");
                self.cond_stack.push(CondFrame {
                    construct: self.cond_next_construct,
                    text: text.clone(),
                    segment: 0,
                });
                self.cond_domains.entry(text).or_insert(CondDomain {
                    max_segment: 0,
                    has_else: false,
                });
            }
            "%elif" | "%elifarch" | "%elifnarch" | "%elifos" | "%elifnos" => {
                if let Some(top) = self.cond_stack.last_mut() {
                    top.segment = top.segment.saturating_add(1);
                }
                if let Some(top) = self.cond_stack.last() {
                    let (segment, text) = (top.segment, top.text.clone());
                    if let Some(domain) = self.cond_domains.get_mut(&text) {
                        domain.max_segment = domain.max_segment.max(segment);
                    }
                }
            }
            "%else" => {
                if let Some(top) = self.cond_stack.last_mut() {
                    top.segment = u32::MAX;
                }
                if let Some(top) = self.cond_stack.last() {
                    let text = top.text.clone();
                    if let Some(domain) = self.cond_domains.get_mut(&text) {
                        domain.has_else = true;
                    }
                }
            }
            "%endif" => {
                self.cond_stack.pop();
            }
            _ => {}
        }
    }

    /// C7: whether a %files line names a path under a `test`/`tests`
    /// directory: a `test`/`tests` path component with a non-empty
    /// component after it is a directory by construction, and a final
    /// component counts only for a directory entry (`%dir` or a
    /// trailing slash). A bare final `test` is a file (`/usr/bin/test`),
    /// not a test dir. `%ghost`/`%exclude` entries ship nothing and
    /// never count.
    ///
    /// Directives are read token-wise, not line-leading: rpm stacks
    /// them (`%attr(...) %dir <path>`, `%attr(...) %ghost <path>`), so
    /// a `%dir`/`%ghost`/`%exclude` token anywhere on the line governs
    /// the next entry after it. A line led by `%dir` marks every
    /// entry on it a directory; a stacked `%dir` marks the next entry
    /// only (the licence scan's `dir_next` model), and a stacked
    /// `%ghost`/`%exclude` likewise skips the next entry only, so
    /// later entries on the line are judged normally. A standalone `#`
    /// token opens a trailing comment.
    fn files_line_has_tests_dir(line: &str) -> bool {
        let trimmed = line.trim();
        if trimmed.starts_with('#') {
            return false;
        }
        // A standalone `#` token opens a trailing comment; the tokens
        // before it are the line's content.
        let tokens: Vec<&str> = trimmed
            .split_whitespace()
            .take_while(|t| !t.starts_with('#'))
            .collect();
        let Some(&first) = tokens.first() else {
            return false;
        };
        let force_dir = first == "%dir";
        let mut dir_next = force_dir;
        // `%ghost`/`%exclude` entries ship nothing; the flag covers
        // the next entry only, like `dir_next`.
        let mut skip_next = false;
        for tok in &tokens {
            match *tok {
                "%dir" => {
                    dir_next = true;
                    continue;
                }
                "%ghost" | "%exclude" => {
                    skip_next = true;
                    continue;
                }
                _ => {}
            }
            // Directive and qualifier words carry no entries; a path
            // token is judged (`%{...}`-led paths are entries, not
            // directives).
            if tok.starts_with('%') && !tok.starts_with("%{") {
                continue;
            }
            if !tok.contains('/') {
                // Not a path: a bare macro or a qualifier argument. A
                // pending `%dir` belongs to the next judged entry.
                continue;
            }
            if skip_next {
                // A pending `%ghost`/`%exclude` skips the next entry
                // only; it also consumes a pending `%dir`, which
                // belonged to that entry.
                skip_next = false;
                if !force_dir {
                    dir_next = false;
                }
                continue;
            }
            let is_dir = dir_next || tok.ends_with('/');
            if !force_dir {
                dir_next = false;
            }
            let comps: Vec<&str> = tok.split('/').collect();
            if comps.iter().enumerate().any(|(i, comp)| {
                (*comp == "test" || *comp == "tests")
                    && (is_dir || comps[i + 1..].iter().any(|c| !c.is_empty()))
            }) {
                return true;
            }
        }
        false
    }

    fn checkline_files(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section != "files" {
            return;
        }

        if !self.files_has_tests && Self::files_line_has_tests_dir(line) {
            self.files_has_tests = true;
        }
        // A `BuildArch: noarch` counts only where it can hold in the
        // same build as this line. The candidates are the package's
        // own declarations plus the main package's (a subpackage
        // inherits the main `BuildArch` unless its own declaration's
        // branch is the taken one), each with the conditional context
        // it was declared under. A declaration in the opposite branch
        // of a shared condition (the `_multibuild` flavour shape)
        // never applies to the line.
        let mut decls: Vec<&Vec<CondFrame>> = Vec::new();
        if let Some(own) = self.package_noarch.get(&self.current_package) {
            decls.extend(own.iter());
        }
        if self.current_package.is_some()
            && let Some(main) = self.package_noarch.get(&None)
        {
            decls.extend(main.iter());
        }
        let noarch = decls
            .iter()
            .any(|decl| cond_contexts_compatible(decl, &self.cond_stack));
        if noarch && self.libdir_re.is_match(line).unwrap_or(false) {
            let pkgname = self
                .current_package
                .clone()
                .unwrap_or_else(|| "(main package)".to_string());
            let detail = line.trim_end();
            self.info(
                out,
                pkg,
                Level::Warning,
                "libdir-macro-in-noarch-package",
                &[&pkgname, detail],
            );
        }
    }

    /// Licence-marking scan: collect per-`%files`-section state
    /// line by line. Runs before `checkline_section` so it sees the
    /// header lines that call consumes; the boundary scan repeats its
    /// header patterns, so the sections judged here are the walker's
    /// sections. `License:`/`Source` collection runs in preamble
    /// regions only - in body sections the same text is prose, a
    /// changelog entry or a shell line, not a tag. `flush_license_marking`
    /// emits the findings.
    fn checkline_license_marking(&mut self, pkg: &SpecPkg, line: &str) {
        if let Some((sec, _)) = spec_section(line) {
            if !self.license_install_join.is_empty() {
                // A continuation left open at the section end:
                // scan what was collected rather than drop it.
                let pending = std::mem::take(&mut self.license_install_join);
                self.license_install_dests
                    .extend(install_copy_docdirs(&pending));
            }
            // Tag collection is a preamble activity: a section
            // header ends it, a `%package` header opens the
            // next package's preamble.
            self.license_preamble = sec == "package";
            if let Some(scan) = self.license_section.take() {
                self.license_sections.push(scan);
            }
            if sec == "files" {
                self.license_section = Some(FilesSectionScan {
                    from_list_file: self.filelist_re.is_match(line).unwrap_or(false),
                    ..Default::default()
                });
            }
            self.license_in_install = sec == "install";
            return;
        }
        if self.license_in_install {
            // A trailing backslash joins the next physical line
            // into this command; scan the logical line once it is
            // complete.
            let mut logical = std::mem::take(&mut self.license_install_join);
            let line = line.strip_suffix('\n').unwrap_or(line);
            let line = line.strip_suffix('\r').unwrap_or(line);
            logical.push_str(line);
            let trailing = logical.bytes().rev().take_while(|b| *b == b'\\').count();
            if trailing % 2 == 1 {
                logical.pop();
                self.license_install_join = logical;
            } else {
                self.license_install_dests
                    .extend(install_copy_docdirs(&logical));
            }
        }
        if self.license_section.is_none() && self.license_preamble {
            let trimmed = line.trim_start();
            if let Some(value) = license_tag_value(trimmed) {
                self.license_tag_seen = true;
                if !license_value_is_public_domain_only(value) {
                    self.license_tags_public_domain = false;
                }
            } else if source_line_is_archive(trimmed) {
                self.archive_source_seen = true;
            }
            if source_line_is_packaged(trimmed) {
                self.packaged_source_seen = true;
            }
        }
        let Some(mut scan) = self.license_section.take() else {
            return;
        };
        self.scan_license_line(pkg, &mut scan, line);
        self.license_section = Some(scan);
    }

    /// Fold one `%files` body line into the section's scan state.
    fn scan_license_line(&self, pkg: &SpecPkg, scan: &mut FilesSectionScan, line: &str) {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            return;
        }
        // A standalone `#` token opens a trailing comment; the tokens
        // before it are the line's content.
        let tokens: Vec<&str> = line
            .split_whitespace()
            .take_while(|t| !t.starts_with('#'))
            .collect();
        let Some(&first) = tokens.first() else {
            return;
        };
        if first == "%doc" {
            let content = tokens.join(" ");
            if tokens[1..].iter().any(|t| {
                let base = t.rsplit('/').next().unwrap_or(t);
                name_carries_licence(base) || glob_prefix_carries_licence(base)
            }) {
                scan.doc_license = true;
            }
            let unqualified_hit = if scan.doc_license_unqualified.is_none()
                && !self.file_qualifier_re.is_match(&content).unwrap_or(false)
            {
                self.license_token_re.find(&content).ok().flatten()
            } else {
                None
            };
            if let Some(m) = unqualified_hit {
                let linenum = pkg.current_linenum.get().unwrap_or(0);
                // The match runs through the whitespace that ends
                // it; the finding's detail is the token alone.
                scan.doc_license_unqualified = Some((m.as_str().trim_end().to_string(), linenum));
            }
            self.scan_license_entries(scan, &tokens[1..], false, true);
            return;
        }
        if first == "%license" {
            // Presence requires the line to carry at least one
            // entry token: a bare `%license` line marks no file.
            if tokens.len() > 1 {
                scan.has_license_line = true;
            }
            self.scan_license_entries(scan, &tokens[1..], false, false);
            return;
        }
        match files_directive(first) {
            Some(FilesDirective::Entry) => {
                self.scan_license_entries(scan, &tokens[1..], false, false);
            }
            Some(FilesDirective::Dir) => {
                self.scan_license_entries(scan, &tokens[1..], true, false);
            }
            // `%ghost` entries carry no shipped content.
            Some(FilesDirective::Ghost) => {}
            None => {
                if unbraced_macro_name(first)
                    .is_some_and(|name| !FILES_DIRECTIVE_WORDS.contains(&name))
                {
                    // An unbraced generator macro (`%pyproject_files`)
                    // expands to entries the text scan cannot see.
                    scan.has_generator_macro = true;
                } else if !first.starts_with('%') || first.starts_with("%{") {
                    self.scan_license_entries(scan, &tokens, false, false);
                }
                // Any other `%`-led line carries no entries the scan
                // can judge.
            }
        }
    }

    /// Judge the entry tokens of one `%files` line for the
    /// licence-marking scan: a licence basename establishes presence,
    /// an explicit entry establishes that the shipped set is textually
    /// visible, a bare macro token marks it opaque.
    fn scan_license_entries(
        &self,
        scan: &mut FilesSectionScan,
        tokens: &[&str],
        force_dir: bool,
        doc_line: bool,
    ) {
        let mut dir_next = force_dir;
        for token in tokens {
            if *token == "%dir" {
                dir_next = true;
                continue;
            }
            if let Some(name) = unbraced_macro_name(token) {
                // A generator macro expands to entries the text scan
                // cannot see; a directive or qualifier word is skipped
                // (its argument rides on the same token for the
                // parenthesised forms, handled below).
                if !FILES_DIRECTIVE_WORDS.contains(&name) {
                    scan.has_generator_macro = true;
                }
                continue;
            }
            if token.starts_with('%') && !token.starts_with("%{") {
                // A qualifier or directive word; its argument rides on
                // the same token and the entries follow it.
                continue;
            }
            if is_bare_macro(token) {
                // A generator token is not a judged entry, so it does
                // not consume a pending `%dir` flag: the flag belongs
                // to the next judged entry, as it does across the
                // unbraced generator and qualifier tokens.
                scan.has_generator_macro = true;
                continue;
            }
            let is_dir = dir_next || token.ends_with('/');
            // A line led by `%dir` marks every token on it a
            // directory; the flag is the line's, not one token's.
            if !force_dir {
                dir_next = false;
            }
            if doc_line && is_dir {
                // A `%doc` directory argument ships the directory's
                // contents, none of which the spec text names.
                scan.has_indeterminate_doc = true;
            }
            if is_dir {
                continue;
            }
            let basename = token.rsplit('/').next().unwrap_or(token);
            if doc_line
                && !basename.contains('.')
                && token.contains('/')
                && !token.contains(['*', '?', '['])
                && !in_exec_location(token)
            {
                // A `%doc` path whose final component carries no
                // extension names a directory as often as a file;
                // the directory's contents are fixed by `%install`,
                // not by the spec text.
                scan.has_indeterminate_doc = true;
            }
            if doc_line
                && basename.contains(['*', '?', '['])
                && !glob_prefix_carries_licence(basename)
                && !glob_prefix_buries_licence_stem(basename)
            {
                // A `%doc` glob whose literal prefix reaches no
                // licence stem guarantees nothing about its matches:
                // the match set is what `%install` left behind, and
                // a licence file may be among it. A prefix that runs
                // a stem into a longer word is the buried-stem shape
                // instead: it shows the stem the names carry, so the
                // section stays decidable.
                scan.has_indeterminate_doc = true;
            }
            if name_carries_licence(basename) || glob_prefix_carries_licence(basename) {
                scan.plain_license_entry = true;
            }
            // An entry under a build-metadata directory (a file
            // inside a `*.dist-info` directory) marks the section
            // too: the build system assembled that tree.
            if token.split('/').any(is_info_entry) {
                scan.has_info_entry = true;
            }
            // An entry evidences a shipped file when it is glob-free
            // and either names a dotted file or sits in an exec
            // location; an extension-less entry elsewhere is a
            // directory name as often as a file name.
            let explicit = !token.contains(['*', '?', '['])
                && (basename.contains('.') || in_exec_location(token));
            if explicit {
                scan.explicit_entries += 1;
                if doc_line || in_doc_location(token) {
                    scan.explicit_doc_entries += 1;
                }
            }
        }
    }

    /// The anchor for the `%install` licence-copy route: a
    /// recorded destination counts when the destination directory
    /// (the destination itself or one of its ancestors) appears as
    /// an entry in some `%files` section of the spec, so the
    /// directory the licence file was copied into is actually
    /// shipped. Lines that carry no shipped entries contribute no
    /// anchor: `%exclude` and `%ghost` lines carry no shipped
    /// content, a `%dir` line ships the directory alone and not the
    /// files copied into it, and `%docdir`, `%defattr` and
    /// conditional lines declare or guard entries rather than
    /// shipping any.
    fn install_dest_shipped(&self, pkg: &SpecPkg) -> bool {
        if self.license_install_dests.is_empty() {
            return false;
        }
        let mut shipped: Vec<&str> = Vec::new();
        let mut in_files = false;
        for line in &pkg.lines {
            if let Some((sec, _)) = spec_section(line) {
                in_files = sec == "files";
                continue;
            }
            if !in_files {
                continue;
            }
            // A standalone `#` token opens a trailing comment; the
            // tokens before it are the line's content.
            let tokens: Vec<&str> = line
                .split_whitespace()
                .take_while(|t| !t.starts_with('#'))
                .collect();
            let Some(&first) = tokens.first() else {
                continue;
            };
            let directive: String = first
                .strip_prefix('%')
                .unwrap_or(first)
                .chars()
                .take_while(|c| c.is_ascii_alphabetic())
                .collect();
            if matches!(
                directive.as_str(),
                "exclude"
                    | "ghost"
                    | "dir"
                    | "docdir"
                    | "defattr"
                    | "if"
                    | "ifarch"
                    | "ifnarch"
                    | "ifos"
                    | "ifnos"
                    | "else"
                    | "endif"
            ) {
                continue;
            }
            shipped.extend(tokens.iter().map(|t| t.trim_end_matches('/')));
        }
        self.license_install_dests.iter().any(|dest| {
            let mut at = dest.as_str();
            loop {
                if shipped.contains(&at) {
                    return true;
                }
                match at.rsplit_once('/') {
                    Some((parent, _)) if !parent.is_empty() => at = parent,
                    _ => return false,
                }
            }
        })
    }

    /// Emit the licence-marking findings from the collected
    /// per-section state: `license-file-as-doc` per unconverted
    /// section, and `no-license-file-in-spec` when no licence file
    /// is marked in any section or installed by an `%install` copy
    /// and every section is textually decidable.
    fn flush_license_marking(&mut self, pkg: &SpecPkg, out: &mut Filter) {
        if let Some(scan) = self.license_section.take() {
            self.license_sections.push(scan);
        }
        let sections = std::mem::take(&mut self.license_sections);
        for scan in &sections {
            if scan.from_list_file || scan.has_generator_macro || scan.has_license_line {
                continue;
            }
            if let Some((token, linenum)) = &scan.doc_license_unqualified {
                pkg.current_linenum.set(Some(*linenum));
                self.info(out, pkg, Level::Warning, "license-file-as-doc", &[token]);
                pkg.current_linenum.set(None);
            }
        }
        if sections.is_empty() {
            return;
        }
        let presence = sections
            .iter()
            .any(|s| s.has_license_line || s.doc_license || s.plain_license_entry)
            || self.install_dest_shipped(pkg);
        let decidable = sections
            .iter()
            .all(|s| !s.from_list_file && !s.has_generator_macro && !s.has_indeterminate_doc);
        let explicit_entries: u32 = sections.iter().map(|s| s.explicit_entries).sum();
        let explicit_doc_entries: u32 = sections.iter().map(|s| s.explicit_doc_entries).sum();
        // Shapes whose shipped set the text scan cannot judge stay
        // silent: build systems that assemble the tree (an info-dir
        // entry rides in the sections), public-domain dedications
        // (no licence file exists), specs assembled from local files
        // (no archive source), and documentation-only packages.
        let auto_assembled = sections.iter().any(|s| s.has_info_entry) || self.packaged_source_seen;
        let public_domain_only = self.license_tag_seen && self.license_tags_public_domain;
        let documentation_only = explicit_entries > 0 && explicit_doc_entries == explicit_entries;
        if !presence
            && decidable
            && explicit_entries > 0
            && !auto_assembled
            && !public_domain_only
            && self.archive_source_seen
            && !documentation_only
        {
            self.info(out, pkg, Level::Error, "no-license-file-in-spec", &[]);
        }
    }

    fn checkline_deprecated_grep(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if ["package", "changelog", "description", "files"].contains(&self.current_section.as_str())
        {
            return;
        }
        let greps: Vec<String> = self
            .deprecated_grep_re
            .captures_iter(line)
            .filter_map(|r| r.ok())
            .filter_map(|cap| cap.get(1).map(|m| m.as_str().to_string()))
            .collect();
        if !greps.is_empty() {
            // The reference passes the list; `add_info` renders it with the
            // Python `str()` of a string list.
            let detail = format!("['{}']", greps.join("', '"));
            self.info(out, pkg, Level::Warning, "deprecated-grep", &[&detail]);
        }
    }

    /// The `%tmpfiles_create` / `%tmpfiles_create_package` macros are
    /// no-ops (tmpfiles.d entries are created by the systemd
    /// package's file triggers); flag the dead call in scriptlets so
    /// packagers remove it.
    fn checkline_obsolete_tmpfiles_macro(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if !RPM_SCRIPTLETS.contains(&self.current_section.as_str()) {
            return;
        }
        let Ok(Some(m)) = self.tmpfiles_macro_re.captures(line) else {
            return;
        };
        let name = m.get(0).map(|m| m.as_str()).unwrap_or("");
        self.info(out, pkg, Level::Info, "obsolete-tmpfiles-macro", &[name]);
    }

    /// An obsolete desktop/mime/icon-cache scriptlet macro:
    /// `%desktop_database_post`, `%mime_database_post` and
    /// `%icon_theme_cache_post` (and the `%postun` forms) are no-ops
    /// now -- the desktop and mime databases and the icon theme cache
    /// are rebuilt by file triggers at install time -- so a spec
    /// should not call them. Fires in scriptlet sections only.
    fn checkline_obsolete_scriptlet_macro(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if !RPM_SCRIPTLETS.contains(&self.current_section.as_str()) {
            return;
        }
        let Ok(Some(caps)) = self.obsolete_scriptlet_macro_re.captures(line) else {
            return;
        };
        let name = caps.get(1).map(|m| m.as_str()).unwrap_or("");
        self.info(
            out,
            pkg,
            Level::Warning,
            "obsolete-scriptlet-macro",
            &[name],
        );
    }

    /// A parse-time construct in a preamble tag value, or a `%include`
    /// directive: `%(...)`, `%{lua:...}`, `%{expand:...}` and
    /// `%{load:...}` are evaluated while the spec is parsed, so their
    /// input reaches the parser before any build section runs. Fires
    /// regardless of the condition stack -- a guarded tag value is
    /// still parsed -- and stays quiet for `%%`-escaped constructs and
    /// for plain macros like `%{version}`.
    fn checkline_parse_time_construct_in_tag(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        // A commented-out line is neither a tag nor a directive.
        if line.trim_start().starts_with('#') {
            return;
        }
        let trimmed = line.trim();
        // `%include` directives are parse-time surface wherever they
        // appear: the exact directive name, so `%includefoo`
        // does not match.
        if parse_directive_line(line).is_some_and(|directive| directive.name == "include") {
            self.info(
                out,
                pkg,
                Level::Warning,
                "parse-time-construct-in-tag",
                &[trimmed],
            );
            return;
        }
        if self.current_section != "package" {
            return;
        }
        // The tag shape this check reads: a bare or numbered
        // tag with no qualifier, as the deleted pattern
        // encoded -- a qualified (`Requires(post):`) or
        // macro-numbered (`Patch%{n}:`) line is not judged
        // here, and neither is a name carrying `_`/`-`, which
        // is no tag name.
        let Some(tag) = parse_tag_line(line) else {
            return;
        };
        if tag.qualifier.is_some() || tag.number == TagNumber::Macro {
            return;
        }
        if self.parse_time_construct_re.is_match(line).unwrap_or(false) {
            self.info(
                out,
                pkg,
                Level::Warning,
                "parse-time-construct-in-tag",
                &[trimmed],
            );
        }
    }

    fn checkline_macros_in_comments(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        // Quote-aware `#` detection: a `#` inside shell quotes does
        // not start a comment.
        let Some(hash_pos) = comment_start_pos(line) else {
            return;
        };
        if hash_pos != 0
            && line.as_bytes()[hash_pos - 1] != b' '
            && line.as_bytes()[hash_pos - 1] != b'\t'
        {
            return;
        }
        let comment = &line[hash_pos + 1..];
        // Ignore special comments like #!BuildIgnore.
        if comment.starts_with('!') {
            return;
        }
        // #482/#1026: rpm expands macros on a comment line before
        // treating it as a comment, so every unescaped macro mention
        // errors (see `comment_macro_mentions`), wherever in the
        // comment it sits.
        for token in comment_macro_mentions(comment) {
            self.info(out, pkg, Level::Error, "macro-in-comment", &[token]);
        }
    }

    fn checkline_python_setup_test(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section == "check"
            && self.python_setup_test_re.is_match(line).unwrap_or(false)
        {
            self.info(
                out,
                pkg,
                Level::Warning,
                "python-setup-test",
                &[without_newline(line)],
            );
        }
    }

    /// Record `%pytest` / `%pytest_arch` invocations in `%check`:
    /// the finding itself is flushed at the end of the run,
    /// once the whole section is known and the main package's
    /// archfulness is settled per invocation.
    fn checkline_python_pytest(&mut self, pkg: &SpecPkg, line: &str) {
        if self.current_section != "check" {
            return;
        }
        if self.pytest_arch_re.is_match(line).unwrap_or(false) {
            self.pytest_arch.push(self.cond_stack.clone());
            return;
        }
        if self.pytest_plain_re.is_match(line).unwrap_or(false) {
            self.pytest_plain.push((
                pkg.current_linenum.get().unwrap_or(0),
                without_newline(line).to_string(),
                self.cond_stack.clone(),
            ));
        }
    }

    /// #1657: a native (archful) Python package runs plain `%pytest`
    /// in `%check` instead of `%pytest_arch`. Fires once per spec, at
    /// the first plain invocation that is neither jointly covered by
    /// the `%pytest_arch` invocations -- every build running the plain
    /// invocation also runs an arch variant, so an arch variant under
    /// one condition does not quiet an unconditional plain invocation,
    /// or one under another condition -- nor covered by the main
    /// package's `BuildArch: noarch` declarations: the declarations
    /// must jointly cover the invocation -- every build running it is
    /// a noarch build -- so a declaration under one condition does not
    /// quiet an unconditional invocation, or one under another
    /// condition. A noarch main package stays quiet, as does a `%check`
    /// section whose plain invocations are all covered by
    /// `%pytest_arch`.
    fn flush_python_pytest_arch(&mut self, pkg: &SpecPkg, out: &mut Filter) {
        if self.pytest_plain.is_empty() {
            return;
        }
        let plain = std::mem::take(&mut self.pytest_plain);
        let arch = std::mem::take(&mut self.pytest_arch);
        let noarch_decls = self.package_noarch.get(&None);
        let hit = plain.iter().find(|(_, _, cond_stack)| {
            if cond_contexts_cover(cond_stack, &arch, &self.cond_domains) {
                return false;
            }
            !noarch_decls
                .is_some_and(|decls| cond_contexts_cover(cond_stack, decls, &self.cond_domains))
        });
        let Some((lineno, line, _)) = hit else {
            return;
        };
        pkg.current_linenum.set(Some(*lineno));
        self.info(
            out,
            pkg,
            Level::Warning,
            "python-pytest-without-pytest-arch",
            &[line],
        );
        pkg.current_linenum.set(None);
    }

    fn checkline_python_setup_install(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section == "install"
            && self.python_setup_install_re.is_match(line).unwrap_or(false)
        {
            self.info(
                out,
                pkg,
                Level::Warning,
                "python-setup-install",
                &[without_newline(line)],
            );
        }
    }

    fn checkline_python_module_def(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.python_module_def_re.is_match(line).unwrap_or(false) {
            self.info(
                out,
                pkg,
                Level::Warning,
                "python-module-def",
                &[without_newline(line)],
            );
        }
    }

    fn checkline_python_sitelib_glob(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section == "files"
            && self.python_sitelib_glob_re.is_match(line).unwrap_or(false)
        {
            self.info(
                out,
                pkg,
                Level::Warning,
                "python-sitelib-glob-in-files",
                &[without_newline(line)],
            );
        }
    }

    fn checkline_shared_dir_glob(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if self.current_section == "files"
            && self.shared_dir_glob_re.is_match(line).unwrap_or(false)
        {
            self.info(
                out,
                pkg,
                Level::Warning,
                "shared-dir-glob-in-files",
                &[without_newline(line)],
            );
        }
    }

    fn checkline_forbidden_controlchars(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if has_forbidden_controlchars(line).is_some() {
            self.info(out, pkg, Level::Warning, "forbidden-controlchar-found", &[]);
        }
    }

    fn check_suse_update_desktop_file(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        if tag_named(line, &["BuildRequires"]).is_some_and(|tag| {
            tag.indent == 0
                && tag.qualifier.is_none()
                && !tag.whitespace_before_colon
                && tag
                    .value
                    .get(.."update-desktop-files".len())
                    .is_some_and(|head| head.eq_ignore_ascii_case("update-desktop-files"))
        }) {
            // No migration path for yast yet.
            if pkg.name.to_lowercase().contains("yast") {
                return;
            }
            self.info(
                out,
                pkg,
                Level::Warning,
                "suse-update-desktop-file-deprecated",
                &["%suse_update_desktop_file is deprecated"],
            );
        }
    }
}

// ---------------------------------------------------------------------
// Silent constructs: three findings decided from the spec text
// alone, collected by a dedicated scan that runs alongside the line
// walker. `subpackage-without-files` is judged once the whole spec has
// been walked; `comment-in-continued-command` fires as the offending
// comment line is reached; `spec-tag-as-shell-variable` candidates are
// judged when their shell section ends, once the section's own
// assignments are all known.

/// One `%package` header, as collected for `subpackage-without-files`.
struct SilentPkgHeader {
    /// The header line exactly as written, trimmed.
    raw: String,
    linenum: u32,
    /// The expanded full package name, when it could be resolved.
    full: Option<String>,
    /// The expanded subpackage token (the part after the main package
    /// name), for the `%{python_files X}` coverage test.
    short: Option<String>,
}

/// Whether `section` is an install-time scriptlet section.
fn sc_is_scriptlet(section: &str) -> bool {
    RPM_SCRIPTLETS.contains(&section)
}

/// Whether the occurrence at byte `i` of `code` sits at command
/// position in its segment: every word before it in the segment is an
/// environment assignment or a shell keyword, so the word itself is
/// the command (or one of its leading assignments).
fn sc_at_command_position(code: &str, i: usize) -> bool {
    let seg_start = code[..i]
        .rfind([';', '&', '|', '('])
        .map(|p| p + 1)
        .unwrap_or(0);
    code[seg_start..i].split_whitespace().all(|w| {
        matches!(
            w,
            "while" | "until" | "do" | "then" | "else" | "elif" | "!" | "{" | "}"
        ) || w.split_once('=').is_some_and(|(name, _)| {
            !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        })
    })
}

/// The interpreter a scriptlet header's `-p` flag names, when it
/// names one: `%post -p /bin/sh`, the glued `-p/bin/sh` included.
fn sc_header_interpreter(line: &str) -> Option<&str> {
    let mut words = line.split_whitespace();
    while let Some(w) = words.next() {
        if w == "-p" {
            return words.next();
        }
        if let Some(rest) = w.strip_prefix("-p")
            && !rest.is_empty()
        {
            return Some(rest);
        }
    }
    None
}

/// Whether `full` is a Python-flavoured package name for the no-arg
/// `%{python_files}` credit: `python-...`, or `python` followed by a
/// digit (`python3-...`, `python311-...`, `python3.11-...`).
fn sc_python_flavour_name(full: &str) -> bool {
    full.strip_prefix("python").is_some_and(|rest| {
        rest.starts_with('-') || rest.as_bytes().first().is_some_and(u8::is_ascii_digit)
    })
}

/// Whether `section` carries shell text: a build section or a
/// scriptlet.
fn sc_is_shell(section: &str) -> bool {
    matches!(section, "prep" | "build" | "install" | "check" | "clean") || sc_is_scriptlet(section)
}

/// Whether the word starting at `i` in `s` is exactly `word`, bounded
/// by a non-identifier character or the end of the string.
fn sc_word_at(s: &str, i: usize, word: &str) -> bool {
    if !s[i..].starts_with(word) {
        return false;
    }
    let after = i + word.len();
    after >= s.len()
        || !matches!(s.as_bytes()[after], b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_')
}

impl SpecCheck {
    /// One pass of macro substitution over `s`: `%%` becomes a
    /// placeholder, `%{nil}` becomes empty, and known names (the
    /// `Name:`/`Version:`/`Release:` tags and single-line
    /// `%define`/`%global` values) are substituted. `None` when a
    /// construct stays unresolved (an unknown macro, a conditional or
    /// a braced form with arguments).
    fn sc_expand_once(&self, s: &str) -> Option<String> {
        let bytes = s.as_bytes();
        let mut out = String::new();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] != b'%' {
                let ch = s[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
                continue;
            }
            if i + 1 < bytes.len() && bytes[i + 1] == b'%' {
                out.push('\u{1}');
                i += 2;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                let close = s[i + 2..].find('}').map(|p| p + i + 2)?;
                let inner = &s[i + 2..close];
                if inner.is_empty() || inner.contains([':', '?', '!', '(', ')', ' ', '\t']) {
                    return None;
                }
                out.push_str(&self.sc_macro_value(inner)?);
                i = close + 1;
                continue;
            }
            let start = i + 1;
            let mut end = start;
            while end < bytes.len()
                && matches!(bytes[end], b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_')
            {
                end += 1;
            }
            if end == start {
                return None;
            }
            out.push_str(&self.sc_macro_value(&s[start..end])?);
            i = end;
        }
        Some(out)
    }

    /// The value a plain macro name expands to in the silent scan.
    fn sc_macro_value(&self, name: &str) -> Option<String> {
        match name {
            "nil" => Some(String::new()),
            "name" => self.sc_main_name.clone(),
            "version" => self.sc_version.clone(),
            "release" => self.sc_release.clone(),
            _ => self
                .sc_defines
                .iter()
                .rev()
                .find(|(n, _)| n == name)
                .map(|(_, v)| v.clone()),
        }
    }

    /// Expand `token` as far as the collected names allow; `None` when
    /// any macro reference stays unresolved.
    fn sc_expand(&self, token: &str) -> Option<String> {
        let mut cur = token.to_string();
        for _ in 0..10 {
            if !cur.contains('%') {
                return Some(cur.replace('\u{1}', "%"));
            }
            cur = self.sc_expand_once(&cur)?;
        }
        if cur.contains('%') {
            None
        } else {
            Some(cur.replace('\u{1}', "%"))
        }
    }

    /// Collect a `%package` header for `subpackage-without-files`.
    fn sc_collect_package_header(&mut self, line: &str, linenum: u32) {
        let rest = line
            .trim_start()
            .strip_prefix("%package")
            .unwrap_or("")
            .trim_start();
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        let mut full_tok: Option<&str> = None;
        let mut short_tok: Option<&str> = None;
        let mut i = 0;
        while i < tokens.len() {
            let t = tokens[i];
            if t == "-n" {
                full_tok = tokens.get(i + 1).copied();
                i += 2;
                continue;
            }
            if t.starts_with('-') {
                i += 1;
                continue;
            }
            short_tok = Some(t);
            break;
        }
        let full_tok = full_tok.map(|t| {
            t.strip_prefix('"')
                .and_then(|t| t.strip_suffix('"'))
                .unwrap_or(t)
        });
        let short_tok = short_tok.map(|t| {
            t.strip_prefix('"')
                .and_then(|t| t.strip_suffix('"'))
                .unwrap_or(t)
        });
        if full_tok.is_none() && short_tok.is_none() {
            // A bare `%package` header is the main package's preamble.
            return;
        }
        let (full, short) = if let Some(ft) = full_tok {
            let full = self.sc_expand(ft);
            let short = match (&full, &self.sc_main_name) {
                (Some(f), Some(m)) => f.strip_prefix(&format!("{m}-")).map(|s| s.to_string()),
                _ => None,
            };
            (full, short)
        } else {
            let se = short_tok.and_then(|t| self.sc_expand(t));
            let full = match (&self.sc_main_name, &se) {
                (Some(m), Some(s)) => Some(format!("{m}-{s}")),
                _ => None,
            };
            (full, se)
        };
        self.sc_pkg_headers.push(SilentPkgHeader {
            raw: line.trim().to_string(),
            linenum,
            full,
            short,
        });
    }

    /// Collect a `%files` header's package coverage.
    fn sc_collect_files_header(&mut self, line: &str) {
        if line.contains("%{lua:") {
            self.sc_files_generated = true;
        }
        // `%{python_files X}` generates the section for X; the
        // argument may itself be a braced macro, so read to the
        // construct's matching close brace.
        let mut rest = line;
        while let Some(pos) = rest.find("%{python_files") {
            let after = &rest[pos + "%{python_files".len()..];
            let mut depth = 1usize;
            let mut close = None;
            let bytes = after.as_bytes();
            let mut k = 0;
            while k < bytes.len() {
                if bytes[k] == b'{' {
                    depth += 1;
                } else if bytes[k] == b'}' {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(k);
                        break;
                    }
                }
                k += 1;
            }
            let Some(close) = close else { break };
            let arg = after[..close].trim();
            if arg.is_empty() {
                // The no-argument form generates the sections for
                // the spec's declared python subpackages.
                self.sc_python_files_all = true;
            } else {
                match self.sc_expand(arg) {
                    Some(v) => self.sc_python_files.push(v),
                    None => self.sc_files_unresolved = true,
                }
            }
            rest = &after[close + 1..];
        }
        let body = line
            .trim_start()
            .strip_prefix("%files")
            .unwrap_or("")
            .trim_start();
        let tokens: Vec<&str> = body.split_whitespace().collect();
        let mut i = 0;
        while i < tokens.len() {
            let t = tokens[i];
            if t == "-f" {
                i += 2;
                continue;
            }
            if t == "-n" {
                if let Some(ft) = tokens.get(i + 1) {
                    match self.sc_expand(
                        ft.strip_prefix('"')
                            .and_then(|t| t.strip_suffix('"'))
                            .unwrap_or(ft),
                    ) {
                        Some(e) => self.sc_files_names.push(e),
                        None => self.sc_files_unresolved = true,
                    }
                }
                return;
            }
            if t.starts_with('-') {
                i += 1;
                continue;
            }
            if t.contains("%{") && !t.contains('}') && !t.contains("python_files") {
                // A braced construct with arguments, split across
                // tokens: it names its package through a macro the
                // text scan cannot resolve.
                self.sc_files_unresolved = true;
                return;
            }
            if t.contains("python_files") {
                // The name coverage of a `%{python_files ...}` header
                // is recorded above; the bare `%python_files` token
                // is the no-argument generation form.
                if t == "%python_files" {
                    self.sc_python_files_all = true;
                }
                return;
            }
            // A short-form name, plain or macro-built: it binds to
            // the subpackage `<main>-<name>`, so record both forms.
            let short = if t.contains('%') {
                match self.sc_expand(t) {
                    Some(e) => e,
                    None => {
                        self.sc_files_unresolved = true;
                        return;
                    }
                }
            } else {
                t.to_string()
            };
            self.sc_files_short.push(short.clone());
            if let Some(m) = &self.sc_main_name {
                self.sc_files_names.push(format!("{m}-{short}"));
            }
            return;
        }
    }

    /// Collect a single-line `%define`/`%global`; returns true when
    /// the line is one. A definition whose value ends in a backslash
    /// opens a multi-line body, tracked by the caller.
    fn sc_collect_define(&mut self, line: &str) -> bool {
        // The exact directive name through the spec model,
        // with the boundary the prefix reads
        // encoded: end of line, or a space/tab after the
        // name -- `%definefoo` is no definition, and neither
        // is a bare `%define` whose line ends there.
        let Some(directive) = parse_directive_line(line) else {
            return false;
        };
        if !matches!(directive.name, "define" | "global" | "undefine")
            || !(directive.rest.is_empty() || directive.rest.starts_with([' ', '\t']))
        {
            return false;
        }
        let rest = directive.args;
        if directive.name == "undefine" {
            let name_tok = rest.split_whitespace().next().unwrap_or("");
            let name = name_tok.split('(').next().unwrap_or("");
            if !name.is_empty() {
                self.sc_defines.retain(|(n, _)| n != name);
            }
            return true;
        }
        let name_tok = rest.split_whitespace().next().unwrap_or("");
        if name_tok.is_empty() {
            return true;
        }
        let value = rest[name_tok.len()..].trim();
        if !name_tok.contains('(') {
            self.sc_defines.retain(|(n, _)| n != name_tok);
            self.sc_defines
                .push((name_tok.to_string(), value.to_string()));
        }
        if value.contains("%files") {
            self.sc_files_generated = true;
        }
        if line.trim_end().ends_with('\\') {
            self.sc_macro_open = true;
        }
        true
    }

    /// Collect the main `Name:`/`Version:`/`Release:` tags, the base
    /// the subpackage names expand from.
    fn sc_collect_name_tags(&mut self, line: &str) {
        // The exact-case, column-zero, unqualified tag shape
        // the prefix reads encoded: `Name:`,
        // `name:`, an indented or qualified spelling collect
        // nothing.
        let Some(tag) = parse_tag_line(line) else {
            return;
        };
        if tag.indent != 0
            || tag.number != TagNumber::Bare
            || tag.qualifier.is_some()
            || tag.whitespace_before_colon
        {
            return;
        }
        for (name, slot) in [("Name", 0usize), ("Version", 1), ("Release", 2)] {
            if tag.name == name {
                let tok = tag.value.split_whitespace().next().unwrap_or("");
                if tok.is_empty() {
                    return;
                }
                let expanded = self.sc_expand(tok);
                if self.sc_name_conflict[slot] || self.sc_name_toks[slot].as_deref() == Some(tok) {
                    return;
                }
                let value = match slot {
                    0 => &mut self.sc_main_name,
                    1 => &mut self.sc_version,
                    _ => &mut self.sc_release,
                };
                if self.sc_name_toks[slot].is_none() {
                    *value = expanded;
                    self.sc_name_toks[slot] = Some(tok.to_string());
                } else if *value != expanded {
                    // A second, different header for the same tag: the
                    // base value is undecidable, not the first header's.
                    *value = None;
                    self.sc_name_conflict[slot] = true;
                }
                return;
            }
        }
    }

    /// Reset the shell state at a section boundary.
    fn sc_reset_shell(&mut self) {
        self.sc_in_single = false;
        self.sc_single_ansi = false;
        self.sc_in_double = false;
        self.sc_ctx.clear();
        self.sc_heredocs.clear();
        self.sc_continuation = false;
        self.sc_if_stack.clear();
        self.sc_macro_open = false;
    }

    /// Judge the current section's `spec-tag-as-shell-variable`
    /// candidates against the assignments the section turned out to
    /// contain, and clear the per-section state.
    fn sc_flush_tag_vars(&mut self, pkg: &SpecPkg, out: &mut Filter) {
        let assigned = std::mem::take(&mut self.sc_assigned);
        let cands = std::mem::take(&mut self.sc_candidates);
        for (linenum, var, written, scriptlet) in &cands {
            if assigned.iter().any(|a| a == var) {
                continue;
            }
            let sugg = match (var.as_str(), *scriptlet) {
                ("name", false) => "%{name} or $RPM_PACKAGE_NAME",
                ("version", false) => "%{version} or $RPM_PACKAGE_VERSION",
                ("release", false) => "%{release} or $RPM_PACKAGE_RELEASE",
                ("name", true) => "%{name}",
                ("version", true) => "%{version}",
                _ => "%{release}",
            };
            let saved_linenum = pkg.current_linenum.get();
            pkg.current_linenum.set(Some(*linenum));
            self.info(
                out,
                pkg,
                Level::Warning,
                "spec-tag-as-shell-variable",
                &[written, sugg],
            );
            pkg.current_linenum.set(saved_linenum);
        }
    }

    /// Record the assignments a shell code fragment makes to the tag
    /// variables: `var=`, `for var`, `read ... var ...` and
    /// `local var`.
    fn sc_collect_assignments(&mut self, code: &str) {
        const VARS: [&str; 3] = ["name", "version", "release"];
        for var in VARS {
            if self.sc_assigned.iter().any(|a| a == var) {
                continue;
            }
            let bytes = code.as_bytes();
            let mut found = false;
            let mut from = 0;
            while let Some(pos) = code[from..].find(var) {
                let i = from + pos;
                let before_ok =
                    i == 0 || matches!(bytes[i - 1], b' ' | b'\t' | b';' | b'&' | b'|' | b'(');
                let after = i + var.len();
                let is_assign = after < bytes.len()
                    && ((bytes[after] == b'=' && bytes.get(after + 1) != Some(&b'='))
                        || (bytes[after] == b'+' && bytes.get(after + 1) == Some(&b'=')));
                if before_ok && is_assign && sc_at_command_position(code, i) {
                    found = true;
                }
                if before_ok {
                    // `for var in ...`: the last shell word before the
                    // variable is `for`, whatever precedes it.
                    let back = code[..i].trim_end();
                    if back
                        .split_whitespace()
                        .last()
                        .map(|w| w.trim_start_matches('('))
                        == Some("for")
                    {
                        found = true;
                    }
                    if sc_word_at(code, i, var) {
                        // `read ... var ...` / `local var ...`: the
                        // variable is a plain word after the builtin in
                        // its segment; leading `VAR=value` words are an
                        // environment prefix on the builtin, not the
                        // builtin itself.
                        for seg in code.split([';', '&', '|']) {
                            let words: Vec<&str> = seg.split_whitespace().collect();
                            let mut k = 0;
                            while k < words.len()
                                && (words[k].contains('=')
                                    || matches!(
                                        words[k],
                                        "while" | "until" | "do" | "then" | "else" | "!"
                                    ))
                            {
                                k += 1;
                            }
                            if k < words.len()
                                && (words[k] == "read" || words[k] == "local")
                                && words[k + 1..]
                                    .iter()
                                    .any(|w| *w == var || w.starts_with(&format!("{var}=")))
                            {
                                found = true;
                            }
                        }
                    }
                }
                if found {
                    break;
                }
                from = after.max(i + 1);
            }
            if found {
                self.sc_assigned.push(var.to_string());
            }
        }
    }

    /// Try to read a tag variable at the `$` at byte `i` of `line`;
    /// on a match, record the candidate and return the index just
    /// past the variable as written.
    fn sc_try_tag_var(&mut self, line: &str, i: usize, linenum: u32) -> Option<usize> {
        let bytes = line.as_bytes();
        let scriptlet = sc_is_scriptlet(&self.sc_section);
        if bytes.get(i + 1) == Some(&b'{') {
            let mut start = i + 2;
            // `${#name}` is the length of `name`, `${!name}` an
            // indirect expansion of it: both read the tag variable.
            if matches!(bytes.get(start), Some(b'#') | Some(b'!')) {
                start += 1;
            }
            let mut end = start;
            while end < bytes.len()
                && matches!(bytes[end], b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_')
            {
                end += 1;
            }
            let name = &line[start..end];
            if !matches!(name, "name" | "version" | "release") {
                return None;
            }
            let written_end = if bytes.get(end) == Some(&b'}') {
                end + 1
            } else if let Some(close) = line[end..].find('}') {
                end + close + 1
            } else {
                end
            };
            self.sc_candidates.push((
                linenum,
                name.to_string(),
                line[i..written_end].to_string(),
                scriptlet,
            ));
            return Some(end);
        }
        let start = i + 1;
        let mut end = start;
        while end < bytes.len()
            && matches!(bytes[end], b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_')
        {
            end += 1;
        }
        if end == start {
            return None;
        }
        let name = &line[start..end];
        if !matches!(name, "name" | "version" | "release") {
            return None;
        }
        self.sc_candidates.push((
            linenum,
            name.to_string(),
            line[i..end].to_string(),
            scriptlet,
        ));
        Some(end)
    }

    /// Scan a heredoc body line (unquoted delimiter) for tag
    /// variables: the body undergoes expansion, but quotes and
    /// comments have no meaning in it.
    fn sc_scan_heredoc_body(&mut self, line: &str, linenum: u32) {
        let bytes = line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'\\' {
                i += 2;
                continue;
            }
            if bytes[i] == b'$'
                && let Some(next) = self.sc_try_tag_var(line, i, linenum)
            {
                i = next;
                continue;
            }
            i += 1;
        }
    }

    /// Scan one shell code line, updating the cross-line quote,
    /// context and heredoc state, recording `spec-tag-as-shell-variable`
    /// candidates and assignments, and setting the continuation flag
    /// the next line's comment test reads.
    fn sc_scan_shell_line(&mut self, line: &str, linenum: u32) {
        let bytes = line.as_bytes();
        let mut i = 0;
        let mut comment_start: Option<usize> = None;
        while i < bytes.len() {
            let c = bytes[i];
            if self.sc_in_single {
                if self.sc_single_ansi && c == b'\\' {
                    i += 2;
                    continue;
                }
                if c == b'\'' {
                    self.sc_in_single = false;
                    self.sc_single_ansi = false;
                }
                i += 1;
                continue;
            }
            if self.sc_in_double {
                if c == b'\\' {
                    i += 2;
                    continue;
                }
                if c == b'"' {
                    self.sc_in_double = false;
                    i += 1;
                    continue;
                }
                if c == b'$'
                    && let Some(next) = self.sc_try_tag_var(line, i, linenum)
                {
                    i = next;
                    continue;
                }
                i += 1;
                continue;
            }
            if c == b'\\' {
                i += 2;
                continue;
            }
            if c == b'\'' {
                self.sc_in_single = true;
                self.sc_single_ansi = i > 0 && bytes[i - 1] == b'$';
                i += 1;
                continue;
            }
            if c == b'"' {
                self.sc_in_double = true;
                i += 1;
                continue;
            }
            if c == b'#' {
                let at_word_start =
                    i == 0 || matches!(bytes[i - 1], b' ' | b'\t' | b';' | b'&' | b'|' | b'(');
                if at_word_start {
                    comment_start = Some(i);
                    break;
                }
                i += 1;
                continue;
            }
            if c == b'$' {
                if bytes.get(i + 1) == Some(&b'(') && bytes.get(i + 2) == Some(&b'(') {
                    self.sc_ctx.push(true);
                    i += 3;
                    continue;
                }
                if bytes.get(i + 1) == Some(&b'(') {
                    self.sc_ctx.push(false);
                    i += 2;
                    continue;
                }
                if let Some(next) = self.sc_try_tag_var(line, i, linenum) {
                    i = next;
                    continue;
                }
                i += 1;
                continue;
            }
            if c == b'(' {
                if bytes.get(i + 1) == Some(&b'(') {
                    self.sc_ctx.push(true);
                    i += 2;
                    continue;
                }
                self.sc_ctx.push(false);
                i += 1;
                continue;
            }
            if c == b')' {
                if bytes.get(i + 1) == Some(&b')') && self.sc_ctx.last() == Some(&true) {
                    // `))` is the single closer of an arithmetic
                    // context, not two nested closers.
                    self.sc_ctx.pop();
                    i += 2;
                    continue;
                }
                self.sc_ctx.pop();
                i += 1;
                continue;
            }
            if c == b'<' && bytes.get(i + 1) == Some(&b'<') {
                if self.sc_ctx.iter().any(|ctx| *ctx) {
                    // `<<` inside arithmetic is a shift, no heredoc.
                    i += 2;
                    continue;
                }
                if bytes.get(i + 2) == Some(&b'<') {
                    // A herestring has no body lines.
                    i += 3;
                    continue;
                }
                // Parse the heredoc operator: optional `-`, blanks,
                // an optional quote, the delimiter word.
                let mut j = i + 2;
                let mut dash = false;
                if bytes.get(j) == Some(&b'-') {
                    dash = true;
                    j += 1;
                }
                while bytes.get(j) == Some(&b' ') || bytes.get(j) == Some(&b'\t') {
                    j += 1;
                }
                let mut quoted = false;
                let mut quote: Option<u8> = None;
                if matches!(bytes.get(j), Some(b'\'') | Some(b'"') | Some(b'\\')) {
                    quoted = true;
                    if matches!(bytes.get(j), Some(b'\'') | Some(b'"')) {
                        quote = bytes.get(j).copied();
                    }
                    j += 1;
                }
                let dstart = j;
                while j < bytes.len()
                    && matches!(bytes[j], b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_' | b'.' | b'-')
                {
                    j += 1;
                }
                if j > dstart {
                    let delim = line[dstart..j].to_string();
                    // Skip the closing quote of a quoted delimiter
                    // before pushing the heredoc: resuming the scan
                    // on it would toggle quote state the delimiter
                    // never opened.
                    if quote.is_some() && bytes.get(j) == quote.as_ref() {
                        j += 1;
                    }
                    self.sc_heredocs.push((delim, quoted, dash));
                    i = j;
                    continue;
                }
                i += 2;
                continue;
            }
            i += 1;
        }
        let code = &line[..comment_start.unwrap_or(bytes.len())];
        self.sc_collect_assignments(code);
        // Counted on the raw slice (bar the line terminator): a
        // backslash followed by blanks is an escaped blank, not a
        // continuation.
        let code = code.strip_suffix('\n').unwrap_or(code);
        let code = code.strip_suffix('\r').unwrap_or(code);
        let trailing = code.bytes().rev().take_while(|b| *b == b'\\').count();
        self.sc_continuation = !self.sc_in_single && trailing % 2 == 1;
    }

    /// Feed one spec line to the silent-constructs scan. Runs before
    /// the section walker consumes header lines, so the scan keeps its
    /// own section and shell state.
    fn checkline_silent_constructs(&mut self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        let linenum = pkg.current_linenum.get().unwrap_or(0);
        if line.contains("%kernel_module_package") {
            self.sc_kmp = true;
        }
        // A multi-line macro body is literal text until its last
        // continuation line: a header-shaped line inside it is body
        // text, so the body is consumed before headers are recognised.
        if self.sc_macro_open {
            if line.contains("%files") {
                self.sc_files_generated = true;
            }
            if !line.trim_end().ends_with('\\') {
                self.sc_macro_open = false;
            }
            return;
        }
        // A section header is recognised regardless of shell quote or
        // heredoc state, and it resets that state.
        let header: Option<String> = spec_section(line).map(|(sec, _)| sec.to_string());
        if let Some(sec) = header {
            if sec == "package" {
                self.sc_collect_package_header(line, linenum);
            }
            if sec == "files" {
                self.sc_collect_files_header(line);
            }
            self.sc_flush_tag_vars(pkg, out);
            self.sc_reset_shell();
            self.sc_non_shell_scriptlet = sc_is_scriptlet(&sec)
                && sc_header_interpreter(line).is_some_and(|interp| {
                    !matches!(
                        interp.rsplit('/').next().unwrap_or(interp),
                        "sh" | "bash" | "dash" | "ash" | "ksh" | "mksh" | "zsh" | "pdksh"
                    )
                });
            self.sc_section = sec;
            return;
        }
        if self.sc_collect_define(line) {
            return;
        }
        let trimmed = line.trim();
        // The exact directive name: `%includefoo`
        // generates nothing and does not make subpackage
        // coverage undecidable.
        if parse_directive_line(line).is_some_and(|directive| directive.name == "include") {
            self.sc_has_include = true;
            return;
        }
        if !sc_is_shell(&self.sc_section) || self.sc_non_shell_scriptlet {
            self.sc_collect_name_tags(line);
            return;
        }
        // Conditional directives are rpm text, not shell: `%else` and
        // `%elif` restore the continuation state saved at the `%if`.
        let first_word = trimmed.split_whitespace().next().unwrap_or("");
        if matches!(
            first_word,
            "%if" | "%ifarch" | "%ifnarch" | "%ifos" | "%ifnos" | "%ifdef" | "%ifndef" | "%ifexpr"
        ) {
            self.sc_if_stack.push(self.sc_continuation);
            return;
        }
        if matches!(
            first_word,
            "%else" | "%elif" | "%elifarch" | "%elifnarch" | "%elifos" | "%elifnos"
        ) {
            if let Some(saved) = self.sc_if_stack.last() {
                self.sc_continuation = *saved;
            }
            return;
        }
        if first_word == "%endif" {
            self.sc_if_stack.pop();
            return;
        }
        // Heredoc bodies: the terminator line is consumed as such; a
        // quoted body is literal, an unquoted body still expands.
        if !self.sc_heredocs.is_empty() {
            let (delim, quoted, dash) = self.sc_heredocs[0].clone();
            let body = line.strip_suffix('\n').unwrap_or(line);
            let body = body.strip_suffix('\r').unwrap_or(body);
            let is_terminator = if dash {
                body.trim_start_matches('\t') == delim
            } else {
                body == delim
            };
            if is_terminator {
                self.sc_heredocs.remove(0);
                self.sc_continuation = false;
                return;
            }
            if !quoted {
                self.sc_scan_heredoc_body(line, linenum);
            }
            return;
        }
        // A comment line: when the previous line continued into it,
        // the comment ends that command.
        if !self.sc_in_single && !self.sc_in_double && trimmed.starts_with('#') {
            if self.sc_continuation {
                let detail = trimmed.to_string();
                self.info(
                    out,
                    pkg,
                    Level::Warning,
                    "comment-in-continued-command",
                    &[&detail],
                );
            }
            let trailing = trimmed.bytes().rev().take_while(|b| *b == b'\\').count();
            self.sc_continuation = trailing % 2 == 1;
            return;
        }
        self.sc_scan_shell_line(line, linenum);
    }

    /// End-of-spec judging for the silent-constructs scan: the last
    /// section's tag variables, then the subpackage coverage.
    fn flush_silent_constructs(&mut self, pkg: &SpecPkg, out: &mut Filter) {
        self.sc_flush_tag_vars(pkg, out);
        if self.sc_kmp || self.sc_has_include || self.sc_files_generated || self.sc_files_unresolved
        {
            self.sc_pkg_headers.clear();
            return;
        }
        let headers = std::mem::take(&mut self.sc_pkg_headers);
        for h in &headers {
            let Some(full) = &h.full else {
                continue;
            };
            if let Some(m) = &self.sc_main_name
                && full == m
            {
                continue;
            }
            let covered = self.sc_files_names.iter().any(|n| n == full)
                || h.short
                    .as_ref()
                    .is_some_and(|s| self.sc_python_files.iter().any(|p| p == s))
                || self
                    .sc_python_files
                    .iter()
                    .any(|p| full.ends_with(&format!("-{p}")));
            // With the main name itself unresolvable, a `-n` header
            // ending in a declared short files name may be that very
            // subpackage; coverage is then undecidable.
            let covered = covered || (self.sc_python_files_all && sc_python_flavour_name(full));
            let covered = covered
                || (self.sc_main_name.is_none()
                    && self
                        .sc_files_short
                        .iter()
                        .any(|sh| full == sh || full.ends_with(&format!("-{sh}"))));
            if !covered {
                pkg.current_linenum.set(Some(h.linenum));
                self.info(
                    out,
                    pkg,
                    Level::Warning,
                    "subpackage-without-files",
                    &[&h.raw],
                );
                pkg.current_linenum.set(None);
            }
        }
    }
}

impl SpecCheck {
    /// `error_details` for `--explain`, mirroring the `__init__` entry
    /// (`SpecCheck.py:124-126`).
    pub fn register_error_details(_config: &Config, out: &mut Filter) {
        out.set_error_detail(
            "obsolete-tmpfiles-macro",
            "The %tmpfiles_create and %tmpfiles_create_package macros are no-ops: \
             tmpfiles.d entries are created by the systemd package's file triggers \
             at install time. Remove the macro call from the scriptlet."
                .to_string(),
        );
    }
}

// ---------------------------------------------------------------------
// #1019: a `%check` that cannot fail. rpm runs build sections under
// `bash -e` and a section's status is its last command's, so three
// shapes cannot stop the build: a runner whose failure a `||` fallback
// absorbs, a runner piped into a pass-through (the pipeline reports
// the last element's status), and a `!`-negated command that is not
// the section's last command (the negation is discarded). Two more
// shapes are dead by construction: `%{?with N}` always expands to
// nothing, and `ctest` under the KDE cmake macros finds no tests
// because they pass `-DBUILD_TESTING=FALSE`. The four masking tags
// are warnings; `with-macro-expands-empty` has no safe use and
// ships as an error: the Factory corpus measurement recorded in
// the ledger found every occurrence to be a condition or value
// that never depends on the named bcond, and `rpmspec` confirms
// all eight forms expand to nothing with the bcond on and off.
const WITH_MACRO_LEVEL: Level = Level::Error;

impl SpecCheck {
    /// Record whole-spec facts and shell-section lines for the #1019
    /// analysis. Runs on every non-header line of the walk.
    fn note_body_line(&mut self, pkg: &SpecPkg, line: &str) {
        let text = without_newline(line);
        if self.cmake_kf_re.is_match(text).unwrap_or(false) {
            self.saw_cmake_kf = true;
        }
        if let Ok(Some(caps)) = self.build_testing_re.captures(text) {
            let value = caps
                .get(1)
                .map(|m| m.as_str().trim_end_matches(')'))
                .unwrap_or("");
            if cmake_true_value(value) {
                self.build_testing_on = true;
            }
        }
        // The exact directive name: a lookalike
        // `%definefoo` disables nothing.
        if parse_directive_line(text)
            .is_some_and(|directive| matches!(directive.name, "define" | "global"))
            && text.contains("__spec_install_post")
            && text.contains("%{nil}")
        {
            self.install_post_nil = true;
        }
        let section = self.current_section.as_str();
        let shell = matches!(section, "prep" | "build" | "install" | "check");
        if section != self.prev_section {
            self.prev_section = section.to_string();
            if shell {
                self.section_instance += 1;
            }
        }
        if shell {
            self.body_lines.push(BodyLine {
                section: section.to_string(),
                instance: self.section_instance,
                lineno: pkg.current_linenum.get().unwrap_or(0),
                text: text.to_string(),
            });
        }
    }

    /// `%{?with N}`, `%{!?without N}` and the other `?`/`!?` forms:
    /// rpm drops the argument of the `?` form, so the expansion is
    /// empty whatever N names. `%%`-escaped text is literal
    /// prose and stays quiet, as does `%{with N}` (no `?`) and
    /// `0%{?with_N}` (a different macro name).
    fn checkline_with_macro_empty(&self, pkg: &SpecPkg, out: &mut Filter, line: &str) {
        let text = without_newline(line);
        for m in self.with_macro_empty_re.find_iter(text) {
            let Ok(m) = m else { break };
            // Run parity, not a single preceding `%`: the run of
            // `%` before the match plus the match's own leading
            // `%` decides liveness -- `%%` is a literal `%`, while
            // `%%%{?with N}` is `%%` plus a live macro that expands
            // empty (same `percent_run_expands` logic as the
            // comment scanner, one expansion pass).
            let run = text.as_bytes()[..m.start()]
                .iter()
                .rev()
                .take_while(|b| **b == b'%')
                .count()
                + 1;
            if !percent_run_expands(run, 1) {
                continue;
            }
            self.info(
                out,
                pkg,
                WITH_MACRO_LEVEL,
                "with-macro-expands-empty",
                &[text.trim()],
            );
            return;
        }
    }

    /// The deferred #1019 analysis: findings that need the whole
    /// section (or the whole spec), emitted at the recorded lines.
    fn flush_check_soundness(&mut self, pkg: &SpecPkg, out: &mut Filter) {
        let hits = soundness_hits(
            &self.body_lines,
            self.saw_cmake_kf,
            self.build_testing_on,
            self.install_post_nil,
        );
        for hit in hits {
            pkg.current_linenum.set(Some(hit.lineno));
            let tag = match hit.kind {
                SoundnessKind::NegatedCommandNotLast => "negated-command-not-last",
                SoundnessKind::CheckExitStatusMasked => "check-exit-status-masked",
                SoundnessKind::CheckPipelineStatusMasked => "check-pipeline-status-masked",
                SoundnessKind::CtestWithTestingDisabled => "ctest-with-testing-disabled",
            };
            self.info(out, pkg, hit.level, tag, &[&hit.detail]);
        }
        pkg.current_linenum.set(None);
    }

    /// #1658: a `BuildRequires: gcc-c++` made redundant by a
    /// `BuildRequires: kf6-extra-cmake-modules` in a compatible
    /// conditional context. `kf6-extra-cmake-modules` Requires the C++
    /// compiler `%cmake_kf6` uses, so the explicit `gcc-c++` adds
    /// nothing. Fires once per spec, at the first `gcc-c++` line
    /// compatible with a kf6 line.
    fn flush_gcc_cxx_kf6(&mut self, pkg: &SpecPkg, out: &mut Filter) {
        if self.kf6_ecm_brs.is_empty() {
            return;
        }
        for (lineno, ctx) in &self.gcc_cxx_brs {
            if self
                .kf6_ecm_brs
                .iter()
                .any(|kctx| cond_contexts_compatible(ctx, kctx))
            {
                pkg.current_linenum.set(Some(*lineno));
                self.info(
                    out,
                    pkg,
                    Level::Warning,
                    "redundant-gcc-cxx-with-kf6-extra-cmake-modules",
                    &["gcc-c++"],
                );
                break;
            }
        }
        pkg.current_linenum.set(None);
    }

    /// #1659/#1660: a Qt SQL driver or QML import used by the sources
    /// without its matching `Requires:`.
    ///
    /// Runs on the SRPM's sources only, after the spec checks: a bare
    /// spec has no sources to grep, so it stays quiet there. The
    /// evidence is the source text — `QSqlDatabase::addDatabase`
    /// driver names from C++ sources, `import` module names from
    /// `*.qml` sources, and the package's own QML URIs from `qmldir`
    /// `module` lines and `%files` directories under `%{_qt6_qmldir}`.
    /// One finding per missing driver or module, at the first
    /// `Requires:` line (line 1 when the spec has none).
    fn check_qt_source_deps(&self, pkg: &Pkg, spec_pkg: &SpecPkg, out: &mut Filter) {
        let (requires_raw, anchor) = collect_plain_requires(&spec_pkg.lines);
        let mut own_uris = collect_own_qml_uris(&spec_pkg.lines);
        let mut state = QtWalkState::new();
        for f in &pkg.files {
            if f.name.ends_with(".spec") {
                continue;
            }
            // Patches carry diff hunks (`+` prefixes), not source text.
            if f.name.ends_with(".patch") || f.name.ends_with(".diff") {
                continue;
            }
            if qt_path_is_test(&f.name) {
                continue;
            }
            qt_walk_top_file(Path::new(&f.path), &f.name, &mut state);
            if state.budget_left == 0 {
                break;
            }
        }
        own_uris.extend(state.evidence.own_uris);
        let anchor_line = anchor.unwrap_or(1);
        for driver in &state.evidence.drivers {
            let Some(required) = QTSQL_DRIVER_REQUIRES
                .iter()
                .find(|(name, _)| name == driver)
                .map(|(_, package)| *package)
            else {
                continue;
            };
            if requires_has_package(&requires_raw, required) {
                continue;
            }
            spec_pkg.current_linenum.set(Some(anchor_line));
            self.info(
                out,
                spec_pkg,
                Level::Warning,
                "qtsql-driver-without-requires",
                &[driver.as_str(), required],
            );
        }
        for module in &state.evidence.qml_imports {
            if own_uris.contains(module) {
                continue;
            }
            if requires_has_qmlimport(&requires_raw, module) {
                continue;
            }
            spec_pkg.current_linenum.set(Some(anchor_line));
            self.info(
                out,
                spec_pkg,
                Level::Warning,
                "qml-import-without-requires",
                &[&format!("qt6qmlimport({module})")],
            );
        }
        spec_pkg.current_linenum.set(None);
    }
}

/// The Qt source evidence (#1659, #1660) the source walk collects.
#[derive(Default)]
struct QtSourceEvidence {
    /// Driver names passed to `QSqlDatabase::addDatabase`.
    drivers: BTreeSet<String>,
    /// Modules imported by `*.qml` sources.
    qml_imports: BTreeSet<String>,
    /// The package's own QML module URIs, from `qmldir` `module` lines.
    own_uris: BTreeSet<String>,
}

/// Walk state for the Qt source walk: the evidence so far and the
/// bytes left under the walk budget.
struct QtWalkState {
    evidence: QtSourceEvidence,
    budget_left: u64,
}

impl QtWalkState {
    fn new() -> Self {
        QtWalkState {
            evidence: QtSourceEvidence::default(),
            budget_left: QT_SOURCE_WALK_BUDGET_BYTES,
        }
    }

    /// Charge `n` bytes against the budget; false when the walk is over
    /// budget and must stop. A single member larger than the remaining
    /// budget stops the walk rather than going negative.
    fn charge(&mut self, n: u64) -> bool {
        if n > self.budget_left {
            self.budget_left = 0;
            return false;
        }
        self.budget_left -= n;
        true
    }
}

/// Which Qt evidence a source file or archive member can carry
/// (#1659, #1660), by name. Anything else is not read.
enum QtSourceKind {
    Cpp,
    Qml,
    Qmldir,
}

fn qt_source_kind(name: &str) -> Option<QtSourceKind> {
    let base = name.rsplit('/').next().unwrap_or(name);
    if base == "qmldir" {
        return Some(QtSourceKind::Qmldir);
    }
    let ext = base.rsplit_once('.').map(|(_, e)| e).unwrap_or("");
    match ext.to_ascii_lowercase().as_str() {
        "cpp" | "cc" | "cxx" | "c" | "c++" | "cppm" | "h" | "hpp" | "hh" | "hxx" | "h++"
        | "ixx" | "mpp" => Some(QtSourceKind::Cpp),
        "qml" => Some(QtSourceKind::Qml),
        _ => None,
    }
}

/// Whether a source path lives under a test directory (#1659, #1660):
/// a test's driver use or import is not a runtime requirement, so it
/// must not fire the finding.
fn qt_path_is_test(path: &str) -> bool {
    path.split('/')
        .any(|seg| matches!(seg, "test" | "tests" | "autotest" | "autotests" | "testing"))
}

/// Cut C++ comments from a source text (#1659, #1660): `//` line
/// comments and `/* */` block comments, outside string literals, so
/// a commented-out call or import stays quiet. Comment characters are
/// replaced with spaces and newlines are kept, so the line structure
/// the `(?m)` patterns anchor on survives and a call wrapped across
/// lines still matches. String state resets at a newline, matching
/// the pre-existing per-line behaviour; a backslash-newline inside a
/// string keeps the string open. A C++ raw string (`R"delim(...)delim"`,
/// with the `R`, `u8R`, `uR`, `UR`, or `LR` prefix) keeps its delimiters
/// but has its contents blanked (spaces, newlines kept), so a quote
/// inside it never opens a string literal and literal code inside it
/// cannot match. Failed closing searches share one per-member budget
/// (`QT_RAW_STRING_TOTAL_BUDGET`): once it is spent, a later raw
/// string is treated as an ordinary string instead.
fn strip_qt_comments(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut raw_failed_spend = 0usize;
    let mut in_single = false;
    let mut in_double = false;
    let mut in_line = false;
    let mut in_block = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_block {
            if b == b'\n' {
                out.push(b);
            } else if b == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                out.push(b' ');
                out.push(b' ');
                i += 2;
                in_block = false;
                continue;
            } else {
                out.push(b' ');
            }
            i += 1;
            continue;
        }
        if in_line {
            if b == b'\n' {
                in_line = false;
                out.push(b);
            } else {
                out.push(b' ');
            }
            i += 1;
            continue;
        }
        if in_single || in_double {
            out.push(b);
            if b == b'\\' && i + 1 < bytes.len() {
                out.push(bytes[i + 1]);
                i += 2;
                continue;
            }
            if in_single && b == b'\'' {
                in_single = false;
            }
            if in_double && b == b'"' {
                in_double = false;
            }
            if b == b'\n' {
                in_single = false;
                in_double = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'\'' => in_single = true,
            b'"' => match raw_string_end(bytes, i, &mut raw_failed_spend) {
                Some(end) => {
                    // Blank the raw string's contents: literal code
                    // inside it (a snippet held as data) is not a live
                    // call. The delimiters stay, and newlines stay, so
                    // the line structure survives.
                    let open = bytes[i + 1..=end]
                        .iter()
                        .position(|&b| b == b'(')
                        .expect("raw string end guarantees an opening paren")
                        + i
                        + 1;
                    let close = end - 1 - (open - (i + 1));
                    for &rb in &bytes[i..=open] {
                        out.push(rb);
                    }
                    for &rb in &bytes[open + 1..close] {
                        out.push(if rb == b'\n' { b'\n' } else { b' ' });
                    }
                    for &rb in &bytes[close..=end] {
                        out.push(rb);
                    }
                    i = end + 1;
                    continue;
                }
                None => in_double = true,
            },
            b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'/' => {
                in_line = true;
                out.push(b' ');
                out.push(b' ');
                i += 2;
                continue;
            }
            b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'*' => {
                in_block = true;
                out.push(b' ');
                out.push(b' ');
                i += 2;
                continue;
            }
            _ => {}
        }
        out.push(b);
        i += 1;
    }
    // Only ever pushes original bytes or spaces, so this cannot fail.
    String::from_utf8(out).expect("comment stripping preserves UTF-8")
}

/// The end index (inclusive) of a C++ raw string opening at the `"`
/// at `quote`: `R"delim(...)delim"`, with the `R`, `u8R`,
/// `uR`, `UR`, or `LR` prefix. `None` when the quote does not open a
/// raw string — the prefix is the tail of a longer identifier, the
/// delimiter is missing or too long, or the closing `)delim"` never
/// arrives within `QT_RAW_STRING_MAX_BYTES`. `failed_spend`
/// accumulates the bytes of failed closing searches in this member;
/// once it reaches `QT_RAW_STRING_TOTAL_BUDGET` the search stops at
/// once, so a member densely packed with unterminated `R"(` costs
/// O(member + budget) instead of O(occurrences x cap). A successful
/// search spends nothing: the caller skips past the raw string, so
/// its scan is never repeated.
fn raw_string_end(bytes: &[u8], quote: usize, failed_spend: &mut usize) -> Option<usize> {
    if quote == 0 || bytes[quote - 1] != b'R' {
        return None;
    }
    // The byte before the prefix must not be part of a longer
    // identifier, or the `R` is the tail of an identifier and the
    // quote opens an ordinary string.
    let r = quote - 1;
    let plain = r == 0 || !(bytes[r - 1].is_ascii_alphanumeric() || bytes[r - 1] == b'_');
    let single = r >= 1
        && matches!(bytes[r - 1], b'u' | b'U' | b'L')
        && (r < 2 || !(bytes[r - 2].is_ascii_alphanumeric() || bytes[r - 2] == b'_'));
    let utf8 = r >= 2
        && bytes[r - 1] == b'8'
        && bytes[r - 2] == b'u'
        && (r < 3 || !(bytes[r - 3].is_ascii_alphanumeric() || bytes[r - 3] == b'_'));
    if !plain && !single && !utf8 {
        return None;
    }
    // The delimiter runs from the quote to the opening paren: at most
    // 16 characters, none of `(`, `)`, `\`, or whitespace.
    let mut j = quote + 1;
    while j < bytes.len() && j - (quote + 1) < 16 {
        match bytes[j] {
            b'(' => break,
            b')' | b'\\' | b' ' | b'\t' | b'\n' | b'\r' => return None,
            _ => j += 1,
        }
    }
    if j >= bytes.len() || bytes[j] != b'(' {
        return None;
    }
    let delim = &bytes[quote + 1..j];
    // The raw string ends at `)delim"`. The search is bounded:
    // an unterminated raw string must not scan to the end
    // of the member for every `R"(` in it. The per-member budget
    // bounds the total across the failed searches in one member.
    let mut k = j + 1;
    let mut scanned = 0usize;
    while k < bytes.len()
        && k - (j + 1) <= QT_RAW_STRING_MAX_BYTES
        && *failed_spend + scanned < QT_RAW_STRING_TOTAL_BUDGET
    {
        if bytes[k] == b')'
            && k + 1 + delim.len() < bytes.len()
            && &bytes[k + 1..k + 1 + delim.len()] == delim
            && bytes[k + 1 + delim.len()] == b'"'
        {
            return Some(k + 1 + delim.len());
        }
        k += 1;
        scanned += 1;
    }
    *failed_spend += scanned;
    None
}

/// Grep one source text for the Qt evidence (#1659, #1660):
/// `QSqlDatabase::addDatabase` driver names from C++ sources, `import`
/// modules from QML sources, `module` URIs from `qmldir` files.
fn grep_qt_text(text: &str, kind: QtSourceKind, evidence: &mut QtSourceEvidence) {
    match kind {
        QtSourceKind::Cpp => {
            let code = strip_qt_comments(text);
            for caps in qtsql_adddatabase_re()
                .captures_iter(&code)
                .filter_map(|r| r.ok())
            {
                if let Some(driver) = caps.get(1) {
                    evidence.drivers.insert(driver.as_str().to_string());
                }
            }
        }
        QtSourceKind::Qml => {
            let code = strip_qt_comments(text);
            for caps in qml_import_re().captures_iter(&code).filter_map(|r| r.ok()) {
                if let Some(module) = caps.get(1) {
                    evidence.qml_imports.insert(module.as_str().to_string());
                }
            }
        }
        QtSourceKind::Qmldir => {
            for line in text.lines() {
                if let Ok(Some(caps)) = qmldir_module_re().captures(line)
                    && let Some(module) = caps.get(1)
                {
                    evidence.own_uris.insert(module.as_str().to_string());
                }
            }
        }
    }
}

/// Grep one source member's bytes (#1659, #1660): when the bytes are
/// themselves an archive (and `depth` is under the nesting cap), walk
/// the archive instead; otherwise grep the text when the name is a
/// source kind. `depth` is the nesting level of the archive the
/// member came from.
fn qt_walk_member_bytes(name: &str, bytes: &[u8], depth: u8, state: &mut QtWalkState) {
    if qt_path_is_test(name) {
        return;
    }
    if depth < QT_SOURCE_WALK_MAX_DEPTH
        && (bytes.starts_with(b"PK\x03\x04")
            || prebuilt::decoder_kind(bytes).is_some()
            || prebuilt::is_tar(bytes))
    {
        qt_walk_archive_bytes(bytes, depth + 1, state);
        return;
    }
    if let Some(kind) = qt_source_kind(name) {
        let text = String::from_utf8_lossy(bytes);
        grep_qt_text(&text, kind, &mut state.evidence);
    }
}

/// Walk one archive's bytes (#1659, #1660): zip, a compressed tar, or
/// a plain tar. `depth` is the nesting level of this archive.
fn qt_walk_archive_bytes(bytes: &[u8], depth: u8, state: &mut QtWalkState) {
    if bytes.starts_with(b"PK\x03\x04") {
        if let Ok(mut archive) = zip::ZipArchive::new(std::io::Cursor::new(bytes)) {
            qt_walk_zip(&mut archive, depth, state);
        }
        return;
    }
    if let Some(kind) = prebuilt::decoder_kind(bytes) {
        if let Some(decoder) = prebuilt::decode(kind, std::io::Cursor::new(bytes)) {
            let mut stream = prebuilt::TarStream::new(decoder);
            qt_walk_tar(&mut stream, depth, state);
        }
        return;
    }
    if prebuilt::is_tar(bytes) {
        let mut stream = prebuilt::TarStream::new(std::io::Cursor::new(bytes));
        qt_walk_tar(&mut stream, depth, state);
    }
}

/// Walk one tar stream's members (#1659, #1660), grepping the text
/// members and recursing into nested archives. Members over the entry
/// cap are read through (not buffered); a short read ends the walk.
/// The budget charges the bytes actually consumed from the stream:
/// each member's header and padding as well as its data,
/// including the long-name / pax headers ahead of a member.
fn qt_walk_tar<R: Read>(stream: &mut prebuilt::TarStream<R>, depth: u8, state: &mut QtWalkState) {
    while state.budget_left > 0 {
        // Charge the stream bytes consumed reaching this member — its
        // 512-byte header, any long-name / pax headers ahead of it,
        // and the previous member's padding — plus the member data
        // itself, which a complete read takes exactly as declared.
        let before = stream.bytes_consumed();
        let Some(entry) = stream.next_regular() else {
            break;
        };
        if !state.charge((stream.bytes_consumed() - before).saturating_add(entry.size)) {
            break;
        }
        if entry.size > prebuilt::MAX_ENTRY_BYTES as u64 {
            let _ = stream.read_through(entry.size);
            continue;
        }
        let Some(bytes) = stream.read_member(entry.size) else {
            break;
        };
        qt_walk_member_bytes(&entry.name, &bytes, depth, state);
    }
}

/// Walk one zip archive's entries (#1659, #1660), grepping the text
/// members and recursing into nested archives.
fn qt_walk_zip<R: Read + Seek>(
    archive: &mut zip::ZipArchive<R>,
    depth: u8,
    state: &mut QtWalkState,
) {
    for i in 0..archive.len() {
        if state.budget_left == 0 {
            break;
        }
        let Ok(mut entry) = archive.by_index(i) else {
            continue;
        };
        let Ok(name) = entry.name() else {
            continue;
        };
        let name = name.into_owned();
        if name.ends_with('/') {
            continue;
        }
        // The declared size is never trusted for the walk decision:
        // read capped at the entry cap plus one byte, and charge what
        // was actually read (see prebuilt::walk_zip). A
        // small-declared/large-actual entry must not bypass the budget
        // on its declared size, and a large-declared/small-actual one
        // must not be skipped outright.
        let mut bytes = Vec::new();
        let read = (&mut entry)
            .take(prebuilt::MAX_ENTRY_BYTES as u64 + 1)
            .read_to_end(&mut bytes);
        if !state.charge(bytes.len() as u64) {
            break;
        }
        if read.is_err() || bytes.len() > prebuilt::MAX_ENTRY_BYTES {
            continue;
        }
        qt_walk_member_bytes(&name, &bytes, depth, state);
    }
}

/// Walk one top-level source file (#1659, #1660): a loose source file
/// is grepped directly; an archive is walked member by member. A zip
/// over the archive cap is skipped (it needs `Seek`); the tar path
/// streams, so it has no such cap.
fn qt_walk_top_file(path: &Path, name: &str, state: &mut QtWalkState) {
    let Ok(mut file) = std::fs::File::open(path) else {
        return;
    };
    let Ok(metadata) = file.metadata() else {
        return;
    };
    let mut prefix = [0u8; 512];
    let mut got = 0;
    while got < prefix.len() {
        match file.read(&mut prefix[got..]) {
            Ok(0) => break,
            Ok(n) => got += n,
            Err(_) => return,
        }
    }
    let prefix = &prefix[..got];
    if file.seek(SeekFrom::Start(0)).is_err() {
        return;
    }
    if prefix.starts_with(b"PK\x03\x04") {
        if metadata.len() > prebuilt::MAX_ARCHIVE_BYTES as u64 {
            return;
        }
        if let Ok(mut archive) = zip::ZipArchive::new(file) {
            qt_walk_zip(&mut archive, 0, state);
        }
        return;
    }
    if let Some(kind) = prebuilt::decoder_kind(prefix) {
        if let Some(decoder) = prebuilt::decode(kind, file) {
            let mut stream = prebuilt::TarStream::new(decoder);
            qt_walk_tar(&mut stream, 0, state);
        }
        return;
    }
    if prebuilt::is_tar(prefix) {
        let mut stream = prebuilt::TarStream::new(file);
        qt_walk_tar(&mut stream, 0, state);
        return;
    }
    if let Some(kind) = qt_source_kind(name) {
        if metadata.len() > prebuilt::MAX_ENTRY_BYTES as u64 {
            return;
        }
        if !state.charge(metadata.len()) {
            return;
        }
        if let Ok(bytes) = std::fs::read(path) {
            let text = String::from_utf8_lossy(&bytes);
            grep_qt_text(&text, kind, &mut state.evidence);
        }
    }
}

/// Plain `Requires:` values across the whole spec (every subpackage),
/// with the first `Requires:` line number for the finding anchor
/// (#1659, #1660). A `Requires:` inside a conditional counts — the
/// packager declared it. Only the main and `%package` preambles
/// declare dependencies: a literal `Requires:` line in
/// `%description` / `%changelog` prose, a scriptlet body (a shell
/// heredoc included), a macro body, or any other section body does
/// not count. Section, conditional-arm and macro-body tracking is
/// the shared `qt_line_states` walk (#1797, #1800). A plain
/// `Requires:` value's own line continuations (`\\`) are joined
/// before parsing; no other line's continuation swallows the next
/// line, as in rpm a `Requires:` after a continued `Summary:` is a
/// tag of its own.
fn collect_plain_requires(lines: &[String]) -> (Vec<String>, Option<u32>) {
    fn plain_requires(text: &str) -> Option<&str> {
        // A plain `Requires:` line: no qualifier, anchored at
        // column zero, no whitespace before the colon.
        let tag = tag_named(text, &["Requires"])?;
        (tag.indent == 0 && tag.qualifier.is_none() && !tag.whitespace_before_colon)
            .then_some(tag.value)
    }
    let states = qt_line_states(lines);
    let mut values = Vec::new();
    let mut anchor = None;
    let mut i = 0;
    while i < lines.len() {
        let state = states[i];
        if state.kind != QtLineKind::Content || !state.in_preamble() {
            i += 1;
            continue;
        }
        if plain_requires(&lines[i]).is_none() {
            i += 1;
            continue;
        }
        let mut logical = lines[i].clone();
        let first = (i + 1) as u32;
        // Join the value's continuation lines. The lines keep
        // their trailing newline, so the backslash test runs on
        // the line without it; a CRLF line ends `\\\r\n`, so the
        // `\r` is stripped too. The joined lines' own section
        // transitions already stand in `states`, so a header
        // spelled in a continuation still opens its section for
        // the lines after it, as in rpm.
        while i + 1 < lines.len() {
            let stripped = without_newline(&logical);
            let stripped = stripped.strip_suffix('\r').unwrap_or(stripped);
            if !stripped.ends_with('\\') {
                break;
            }
            // Drop the line ending and the backslash, then join the
            // next physical line.
            logical.truncate(stripped.len() - 1);
            i += 1;
            logical.push_str(&lines[i]);
        }
        if let Some(value) = plain_requires(&logical) {
            if anchor.is_none() {
                anchor = Some(first);
            }
            // A `#` comment can name the required package:
            // only the dependency list before it counts.
            let value = match value.split_once('#') {
                Some((head, _)) => head,
                None => value,
            };
            values.push(value.to_string());
        }
        i += 1;
    }
    (values, anchor)
}

/// Whether any plain `Requires:` value names `package`: an
/// exact token, with a macro suffix cut (`qt6-sql-sqlite%{?_isa}`
/// counts) and version operators / rich-dep punctuation ignored.
fn requires_has_package(requires_raw: &[String], package: &str) -> bool {
    requires_raw.iter().any(|raw| {
        raw.split(|c: char| {
            c.is_whitespace() || matches!(c, ',' | '(' | ')' | '<' | '>' | '=' | '!' | '|' | '&')
        })
        .map(|token| token.split('%').next().unwrap_or(""))
        .any(|token| token == package)
    })
}

/// Whether any plain `Requires:` value declares
/// `qt6qmlimport(<module>)`. The closing paren keeps the
/// match exact: `qt6qmlimport(QtQuick.Controls)` is not a match for
/// `QtQuick`.
fn requires_has_qmlimport(requires_raw: &[String], module: &str) -> bool {
    let wanted = format!("qt6qmlimport({module})");
    requires_raw.iter().any(|raw| raw.contains(&wanted))
}

/// The package's own QML module URIs from `%files` entries under
/// `%{_qt6_qmldir}` (or the `%_qt6_qmldir`, `%{_libdir}/qt6/qml`,
/// literal `/usr/lib/qt6/qml` / `/usr/lib64/qt6/qml` spellings)
/// (#1660, #1690). A directory entry names the module directly; a
/// file entry names it through its parent directory — the module is
/// the directory holding the `qmldir` file. `%exclude`d directories
/// do not count either. Section, conditional-arm and macro-body
/// tracking is the shared `qt_line_states` walk (#1797, #1800), so
/// a `%files` lookalike or a qmldir path inside a macro definition
/// names no module, and an entry in a conditional's sibling arm
/// stands where that arm starts, not where the previous arm ended.
fn collect_own_qml_uris(lines: &[String]) -> BTreeSet<String> {
    let states = qt_line_states(lines);
    let mut uris = BTreeSet::new();
    for (line, state) in lines.iter().zip(&states) {
        if state.kind != QtLineKind::Content || !state.in_files() {
            continue;
        }
        if line.trim_start().starts_with('#') {
            continue;
        }
        if line.trim_start().starts_with("%exclude") {
            continue;
        }
        if let Ok(Some(caps)) = qt6_qmldir_files_re().captures(line)
            && let Some(path) = caps.get(1)
        {
            // A glob or macro truncated the path: the capture
            // stops at the first character outside the path class, so
            // a `%`, `*` or `?` right after it means the path names
            // no module.
            if matches!(line[path.end()..].chars().next(), Some('%' | '*' | '?')) {
                continue;
            }
            if let Some(uri) = qmldir_files_path_to_uri(path.as_str()) {
                uris.insert(uri);
            }
        }
    }
    uris
}

/// Whether `s` is one QML module URI segment: a leading
/// letter or underscore, then letters, digits, or underscores.
fn qml_segment_valid(s: &str) -> bool {
    s.chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// A `%files` qmldir path as a QML module URI: path segments
/// joined with `.`. A segment that is not a QML identifier (a macro,
/// a file name, a dash) disqualifies the path.
fn qmldir_path_to_uri(path: &str) -> Option<String> {
    let segments: Vec<&str> = path.split('/').filter(|s| !s.is_empty()).collect();
    if segments.is_empty() {
        return None;
    }
    if !segments.iter().all(|s| qml_segment_valid(s)) {
        return None;
    }
    Some(segments.join("."))
}

/// A `%files` qmldir path as a QML module URI (#1660, #1690): a file
/// entry names the module through its parent directory, while a bare
/// directory entry names the module itself — the old trailing-slash
/// capture recorded the parent of a slash-less directory entry
/// instead. A trailing segment that cannot be a module segment is a
/// file name; a trailing slash marks a directory entry outright
/// (except for the `qmldir` file itself). A lone file at the qml
/// root names no module.
fn qmldir_files_path_to_uri(path: &str) -> Option<String> {
    let had_slash = path.ends_with('/');
    let path = path.trim_end_matches('/');
    if path.is_empty() || path == "qmldir" {
        return None;
    }
    let dir = match path.rsplit_once('/') {
        Some((parent, "qmldir")) => parent,
        Some((parent, last)) if !had_slash && !qml_segment_valid(last) => parent,
        _ => path,
    };
    if dir.is_empty() {
        return None;
    }
    qmldir_path_to_uri(dir)
}

/// A CMake truthy value for `-DBUILD_TESTING`: `1`, `ON`, `YES`,
/// `TRUE`, `Y` or a non-zero number, case-insensitive.
fn cmake_true_value(value: &str) -> bool {
    if ["on", "yes", "true", "y"]
        .iter()
        .any(|w| value.eq_ignore_ascii_case(w))
    {
        return true;
    }
    value.parse::<i64>().map(|n| n != 0).unwrap_or(false)
}

/// Which of the deferred soundness findings a [`SoundnessHit`]
/// carries; the emitted tag is fixed per kind (see
/// `flush_check_soundness`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SoundnessKind {
    NegatedCommandNotLast,
    CheckExitStatusMasked,
    CheckPipelineStatusMasked,
    CtestWithTestingDisabled,
}

struct SoundnessHit {
    lineno: u32,
    level: Level,
    kind: SoundnessKind,
    detail: String,
}

/// A test runner from the closed list in #1019 §3: make/ninja
/// `check`/`test`, ctest, pytest, pyunittest, meson test, cargo test,
/// go test, prove, runtest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Runner {
    Make,
    Ninja,
    Ctest,
    Pytest,
    Pyunittest,
    Meson,
    Cargo,
    Go,
    Prove,
    Runtest,
}

/// `VAR=value` (or `VAR+=value`) as a shell word.
fn is_assignment(word: &str) -> bool {
    let Some(eq) = word.find('=') else {
        return false;
    };
    let name = word[..eq].trim_end_matches('+');
    !name.is_empty()
        && name
            .chars()
            .next()
            .map(|c| c.is_ascii_alphabetic() || c == '_')
            .unwrap_or(false)
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The command word of a statement: the first word that is not an
/// assignment, `env` or a negation, reduced to its basename.
fn command_word(stmt: &str) -> Option<String> {
    for word in stmt.split_whitespace() {
        let word = if word.starts_with('%') {
            word
        } else {
            word.trim_matches(|c| matches!(c, '(' | ')' | '{' | '}' | ';'))
        };
        if word == "!" || word == "env" || is_assignment(word) {
            continue;
        }
        return Some(word.rsplit('/').next().unwrap_or(word).to_string());
    }
    None
}

/// The keyword a statement opens with, if any: the first word past
/// assignments, `env`, `!` and a leading `do`/`then`/`else`/`elif`.
/// `if`/`fi` can share a statement with those (`for f ...; do if ...
/// ; then`, `then if ...; then`), and only the word after them counts
/// for the `if` depth -- otherwise the `if` is missed and a strip in
/// its arm is judged at the outer depth. A statement opening with `(`
/// is a subshell (or arithmetic): any `if`/`fi` after it on that
/// line lives inside the parens, and `split_statements` never splits
/// there, so this function does not look inside -- the multi-line
/// subshell case is tracked instead by the paren depth
/// `checkline_manual_strip` carries alongside the `if` depth.
/// Returns the basename, the way `command_word` does.
fn effective_keyword(stmt: &str) -> Option<String> {
    for raw in stmt.split_whitespace() {
        // Scan the raw words for the subshell opener: `stmt_words`
        // trims the parens away, so it cannot see it. The opener can
        // hide behind `!`/`env`/assignments, so the check runs before
        // the skip below.
        if raw.starts_with('(') {
            return None;
        }
        let word = if raw.starts_with('%') {
            raw
        } else {
            raw.trim_matches(|c| matches!(c, '(' | ')' | '{' | '}' | ';'))
        };
        if word.is_empty()
            || word == "!"
            || word == "env"
            || word == "do"
            || matches!(word, "then" | "else" | "elif")
            || is_assignment(word)
        {
            continue;
        }
        return Some(word.rsplit('/').next().unwrap_or(word).to_string());
    }
    None
}

/// The runner a statement invokes, if any. Only the statement's
/// command position counts: prose mentioning a runner is not a run.
fn runner_of(stmt: &str) -> Option<Runner> {
    let toks: Vec<&str> = stmt
        .split_whitespace()
        .map(|t| {
            if t.starts_with('%') {
                t
            } else {
                t.trim_matches(|c| matches!(c, '(' | ')' | '{' | '}' | ';'))
            }
        })
        .collect();
    let mut i = 0;
    while i < toks.len() && (toks[i] == "!" || toks[i] == "env" || is_assignment(toks[i])) {
        i += 1;
    }
    let word = *toks.get(i)?;
    let base = word.rsplit('/').next().unwrap_or(word);
    let later = &toks[i + 1..];
    let has_later = |w: &str| later.contains(&w);
    match base {
        "make" | "gmake" | "%{__make}" | "%__make" => {
            if has_later("check") || has_later("test") {
                return Some(Runner::Make);
            }
        }
        "ninja" | "%{__ninja}" => {
            if has_later("test") || has_later("check") {
                return Some(Runner::Ninja);
            }
        }
        "ctest" => return Some(Runner::Ctest),
        "meson" => {
            if has_later("test") {
                return Some(Runner::Meson);
            }
        }
        "%meson_test" => return Some(Runner::Meson),
        "cargo" => {
            if has_later("test") {
                return Some(Runner::Cargo);
            }
        }
        "%cargo_test" => return Some(Runner::Cargo),
        "go" => {
            if has_later("test") {
                return Some(Runner::Go);
            }
        }
        "prove" => return Some(Runner::Prove),
        "runtest" => return Some(Runner::Runtest),
        _ => {}
    }
    if word.starts_with("%ctest") {
        return Some(Runner::Ctest);
    }
    if base == "pytest" || base.starts_with("pytest") || word == "%pytest" {
        return Some(Runner::Pytest);
    }
    if base.contains("pyunittest") {
        return Some(Runner::Pyunittest);
    }
    if later.windows(2).any(|w| w[0] == "-m" && w[1] == "unittest") {
        return Some(Runner::Pyunittest);
    }
    None
}

/// How a statement uses `strip`, if it invokes it at all.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StripUse {
    /// An unconditional strip of an installed file.
    Manual,
    /// The strip strips nothing in place (`-o`/`--output-file`,
    /// `--version`/`--help`/`--info`, including abbreviations unique
    /// among those long options).
    NonStripping,
}

/// The words of a statement, trimmed the way `command_word` trims
/// them: macro words keep their braces, other words lose surrounding
/// group punctuation.
fn stmt_words(stmt: &str) -> Vec<&str> {
    stmt.split_whitespace()
        .map(|t| {
            if t.starts_with('%') {
                t
            } else {
                t.trim_matches(|c| matches!(c, '(' | ')' | '{' | '}' | ';'))
            }
        })
        .collect()
}

/// Whether `word` names a strip command: `strip` -- bare or
/// absolute -- or its `llvm-strip`/`eu-strip` siblings,
/// or the `%{__strip}`/`%__strip` macro.
fn is_strip_word(word: &str) -> bool {
    let base = word.rsplit('/').next().unwrap_or(word);
    base == "strip"
        || base == "llvm-strip"
        || base == "eu-strip"
        || word == "%{__strip}"
        || word == "%__strip"
}

/// The `strip` invocation a statement carries, if any. The command
/// word must be `strip` -- bare, absolute (`/usr/bin/strip`), its
/// `llvm-strip`/`eu-strip` siblings, or the `%{__strip}`/`%__strip`
/// macro -- reached past assignments, `env` (with its options),
/// `!`, a leading `if`/`while`/`until` (whose condition runs
/// unconditionally), a leading `do` (a loop body runs) and a
/// leading `command`. `find -exec strip` and `xargs strip` count
/// too: the strip there is the `-exec`/`-execdir` operand, or the
/// `xargs` command word. A strip whose options redirect the output
/// or only report strips nothing in place. Leading `then`/`else`/
/// `elif` words are skipped -- conditionality is the caller's job
/// (`strip_if_depth` in `checkline_manual_strip`), not this
/// function's.
fn strip_use_of(stmt: &str) -> Option<StripUse> {
    let words = stmt_words(stmt);
    let mut i = 0;
    let mut after_env = false;
    let mut skip_next = false;
    while i < words.len() {
        if skip_next {
            skip_next = false;
            i += 1;
            continue;
        }
        let word = words[i];
        if word.is_empty()
            || word == "!"
            || word == "if"
            || word == "while"
            || word == "until"
            || word == "do"
            || word == "command"
            || matches!(word, "then" | "else" | "elif")
            || is_assignment(word)
        {
            i += 1;
            continue;
        }
        if word == "env" {
            // `env` may carry options before the command
            // (`env -i strip`, `env -u FOO strip`): keep skipping
            // `-...` words, and the value word after `-u`/`--unset`.
            after_env = true;
            i += 1;
            continue;
        }
        if after_env && word.len() > 1 && word.starts_with('-') {
            if word == "--" {
                after_env = false;
            } else if matches!(
                word,
                "-u" | "--unset" | "-a" | "--argv0" | "-C" | "--chdir" | "-S" | "--split-string"
            ) {
                // Each takes its value as the next word
                // (`--opt=value` carries it inline, so the bare
                // form is the only one that consumes; #1695).
                // The signal options stay out deliberately:
                // `--block-signal`/`--default-signal`/
                // `--ignore-signal` take an OPTIONAL value
                // (`--block-signal[=SIG]`), so the bare form
                // never consumes the next word.
                skip_next = true;
            }
            i += 1;
            continue;
        }
        break;
    }
    let word = words.get(i)?;
    let base = word.rsplit('/').next().unwrap_or(word);
    if base == "find" {
        return find_exec_strip_use(&words[i + 1..]);
    }
    if base == "xargs" {
        return xargs_strip_use(&words[i + 1..]);
    }
    if !is_strip_word(word) {
        return None;
    }
    if strip_redirects_output(&words[i + 1..]) {
        return Some(StripUse::NonStripping);
    }
    Some(StripUse::Manual)
}

/// The `strip` a `find -exec`/`-execdir` operand carries, if any:
/// the command word after `-exec`/`-execdir`, judged the way a
/// direct strip is (a redirecting `-o` stays quiet). The operand
/// ends at the `;`/`+` terminator.
fn find_exec_strip_use(args: &[&str]) -> Option<StripUse> {
    let mut result = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] != "-exec" && args[i] != "-execdir" {
            i += 1;
            continue;
        }
        let Some(cmd) = args.get(i + 1) else {
            return result;
        };
        if is_strip_word(cmd) {
            let end = args[i + 2..]
                .iter()
                .position(|w| matches!(*w, ";" | "+" | "\\"))
                .map(|p| i + 2 + p)
                .unwrap_or(args.len());
            if strip_redirects_output(&args[i + 2..end]) {
                if result.is_none() {
                    result = Some(StripUse::NonStripping);
                }
            } else {
                return Some(StripUse::Manual);
            }
        }
        i += 2;
    }
    result
}

/// Whether an `xargs` option word takes its value as the next
/// word: a separate value word only when the option carries no
/// attached value (`-n 1`, `--max-args 1`) -- `-n1` and
/// `--max-args=1` carry it inline.
fn xargs_opt_takes_next(arg: &str) -> bool {
    if let Some(long) = arg.strip_prefix("--") {
        if long.contains('=') {
            return false;
        }
        return matches!(
            long,
            "max-args"
                | "delimiter"
                | "arg-file"
                | "max-procs"
                | "max-lines"
                | "max-chars"
                | "process-slot-var"
        );
    }
    let Some(short) = arg.strip_prefix('-') else {
        return false;
    };
    let first = short.chars().next().unwrap_or('\0');
    short.len() == 1 && matches!(first, 'n' | 'I' | 'd' | 'L' | 'P' | 'a' | 'E' | 's')
}

/// The `strip` an `xargs` invocation carries, if any: the command
/// word after the `xargs` options, judged the way a direct strip
/// is. A bare `xargs` (no command word) feeds `echo`.
fn xargs_strip_use(args: &[&str]) -> Option<StripUse> {
    let mut j = 0;
    while j < args.len() {
        let arg = args[j];
        if arg == "--" {
            j += 1;
            break;
        }
        if arg.len() > 1 && arg.starts_with('-') {
            j += 1;
            if xargs_opt_takes_next(arg) {
                j += 1;
            }
            continue;
        }
        break;
    }
    let cmd = args.get(j)?;
    if !is_strip_word(cmd) {
        return None;
    }
    if strip_redirects_output(&args[j + 1..]) {
        return Some(StripUse::NonStripping);
    }
    Some(StripUse::Manual)
}

/// The `strip` a command-substitution span inside a statement
/// carries, if any: the content of each `$(...)` / backtick span is
/// judged the way a statement is, so `$(strip ...)` and
/// `` `strip ...` `` count while `$(strip -o ...)` stays quiet.
/// Spans inside single quotes are literal text, not substitutions;
/// nesting recurses (`$(echo $(strip ...))`).
fn subst_strip_use(stmt: &str) -> Option<StripUse> {
    let b = stmt.as_bytes();
    let (mut sq, mut dq) = (false, false);
    let mut i = 0;
    let mut result = None;
    while i < b.len() {
        match b[i] {
            b'\\' if !sq => {
                i += 2;
                continue;
            }
            b'\'' if !dq => sq = !sq,
            b'"' if !sq => dq = !dq,
            b'$' if !sq && b.get(i + 1) == Some(&b'(') => {
                let Some(end) = subst_close(stmt, i + 2) else {
                    return result;
                };
                let inner = &stmt[i + 2..end];
                result = subst_best(result, span_strip_use(inner));
                i = end + 1;
                continue;
            }
            b'`' if !sq => {
                let mut j = i + 1;
                let mut end = None;
                while j < b.len() {
                    if b[j] == b'\\' && j + 1 < b.len() {
                        j += 2;
                        continue;
                    }
                    if b[j] == b'`' {
                        end = Some(j);
                        break;
                    }
                    j += 1;
                }
                let Some(end) = end else {
                    return result;
                };
                let inner = &stmt[i + 1..end];
                result = subst_best(result, span_strip_use(inner));
                i = end + 1;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    result
}

/// The index of the `)` closing the `$(` whose content starts at
/// `start`, or `None` when the substitution never closes.
fn subst_close(text: &str, start: usize) -> Option<usize> {
    let b = text.as_bytes();
    let (mut sq, mut dq) = (false, false);
    let mut depth = 1i32;
    let mut i = start;
    while i < b.len() {
        match b[i] {
            b'\\' if !sq => {
                i += 2;
                continue;
            }
            b'\'' if !dq => sq = !sq,
            b'"' if !sq => dq = !dq,
            b'(' if !sq && !dq => depth += 1,
            b')' if !sq && !dq => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Judge a substitution span's content: each top-level statement
/// through `strip_use_of`, each nested span through
/// `subst_strip_use`.
fn span_strip_use(inner: &str) -> Option<StripUse> {
    let mut result = None;
    for stmt in split_statements(inner, 0) {
        result = subst_best(result, strip_use_of(&stmt.text));
        result = subst_best(result, subst_strip_use(&stmt.text));
    }
    result
}

/// The stronger of two `StripUse` readings: `Manual` beats
/// `NonStripping`, which beats nothing.
fn subst_best(a: Option<StripUse>, b: Option<StripUse>) -> Option<StripUse> {
    match (a, b) {
        (Some(StripUse::Manual), _) | (_, Some(StripUse::Manual)) => Some(StripUse::Manual),
        (Some(_), _) | (_, Some(_)) => Some(StripUse::NonStripping),
        _ => None,
    }
}

/// Whether `strip`'s options keep it from stripping an installed
/// file in place: `-o`/`--output-file` writes the stripped copy elsewhere,
/// and `--version`/`--help`/`--info` only report -- an abbreviation of
/// one of those long options counts too. The prefix is unique
/// among the quiet options only: `--o`/`--out` are ambiguous against
/// real `strip` and fail the build, so no warning is lost.
/// Every other option
/// (`-s`, `-g`, `--strip-unneeded`, `-R`, `-N`, `-K`, `-p`, ...) still
/// strips the file in place -- including bare `--only-keep-debug`,
/// which strips everything but the debug info from the file itself
/// (binutils: "Strip everything but the debug information"; only
/// `-o`/`--output-file` writes elsewhere). Option parsing stops at `--`; a
/// short option that takes a value (`-F`, `-R`, `-N`, `-K`, `-o`)
/// consumes the rest of its token, or the next word when the token
/// ends there.
fn strip_redirects_output(args: &[&str]) -> bool {
    let mut i = 0;
    while i < args.len() {
        let arg = args[i];
        if arg == "--" {
            return false;
        }
        if let Some(long) = arg.strip_prefix("--") {
            let name = long.split('=').next().unwrap_or(long);
            // A prefix unique among the quiet long options counts
            // (`--out`/`--vers` like `--output-file`/`--version`, #1669).
            // `--o`/`--out` are ambiguous against real `strip`
            // (`--output-file`, `--output-format`, `--output-target`,
            // and `--only-keep-debug` for `--o` only),
            // so such an invocation fails the build instead.
            let matches = ["output-file", "version", "help", "info"]
                .iter()
                .filter(|quiet| quiet.starts_with(name))
                .count();
            if !name.is_empty() && matches == 1 {
                return true;
            }
            i += 1;
            continue;
        }
        if arg.len() > 1 && arg.starts_with('-') {
            let mut consumes_next = false;
            for (idx, c) in arg[1..].char_indices() {
                match c {
                    'o' | 'h' | 'V' => return true,
                    'F' | 'R' | 'N' | 'K' => {
                        consumes_next = idx + 1 == arg.len() - 1;
                        break;
                    }
                    _ => {}
                }
            }
            i += 1;
            if consumes_next {
                i += 1;
            }
            continue;
        }
        i += 1;
    }
    false
}

/// The operator preceding a statement in its logical line.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Op {
    Start,
    And,
    Or,
    Semi,
    Pipe,
}

struct Stmt {
    op: Op,
    text: String,
}

/// Split a logical line into statements at top-level `&&`, `||`,
/// `;`, `|` and background `&`, honouring quotes, backslash escapes
/// and parenthesis depth (operators inside `$(...)` or a subshell do
/// not split). The recorded operator is the one *preceding* each
/// statement. `initial` is the open-subshell depth the line
/// continues with: a `;` splits once a `)` has
/// closed that depth back to 0, so `fi ); strip ...` is two
/// statements instead of one.
#[allow(unused_assignments)] // the final cut! assigns an operator nothing reads
fn split_statements(text: &str, initial: i32) -> Vec<Stmt> {
    let bytes = text.as_bytes();
    let mut stmts = Vec::new();
    let mut op = Op::Start;
    let mut seg_start = 0usize;
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    let mut depth: i32 = initial;
    let mut i = 0usize;
    macro_rules! cut {
        ($end:expr, $next_op:expr) => {
            let seg = text[seg_start..$end].trim();
            if !seg.is_empty() {
                stmts.push(Stmt {
                    op,
                    text: seg.to_string(),
                });
            }
            op = $next_op;
        };
    }
    while i < bytes.len() {
        let c = bytes[i];
        if escaped {
            escaped = false;
            i += 1;
            continue;
        }
        if c == b'\\' && !in_single {
            escaped = true;
            i += 1;
            continue;
        }
        if c == b'\'' && !in_double {
            in_single = !in_single;
            i += 1;
            continue;
        }
        if c == b'"' && !in_single {
            in_double = !in_double;
            i += 1;
            continue;
        }
        if !in_single && !in_double {
            match c {
                b'(' => depth += 1,
                // A `)` that is a case-pattern terminator (or an
                // unmatched close) must not drive the depth below
                // zero, or the `;` after it never splits and a
                // trailing unconditional strip is missed.
                b')' => depth = (depth - 1).max(0),
                _ => {}
            }
            if depth == 0 {
                if c == b'&' && bytes.get(i + 1) == Some(&b'&') {
                    cut!(i, Op::And);
                    i += 2;
                    seg_start = i;
                    continue;
                }
                if c == b'|' && bytes.get(i + 1) == Some(&b'|') {
                    cut!(i, Op::Or);
                    i += 2;
                    seg_start = i;
                    continue;
                }
                if c == b'|' {
                    cut!(i, Op::Pipe);
                    i += if bytes.get(i + 1) == Some(&b'&') {
                        2
                    } else {
                        1
                    };
                    seg_start = i;
                    continue;
                }
                if c == b';' {
                    cut!(i, Op::Semi);
                    i += 1;
                    seg_start = i;
                    continue;
                }
                if c == b'&' && (i == 0 || bytes[i - 1] != b'>') {
                    cut!(i, Op::Semi);
                    i += 1;
                    seg_start = i;
                    continue;
                }
            }
        }
        i += 1;
    }
    cut!(bytes.len(), Op::Start);
    stmts
}

/// A statement with brace-group decoration removed, for the
/// fallback-shape tests in `fallback_masks`.
fn clean_stmt(text: &str) -> &str {
    text.trim()
        .trim_start_matches(['{', ' '])
        .trim_end_matches(['}', ')', ' '])
}

/// An `exit` statement that propagates a failure: a bare `exit`
/// (the runner's own status) or an exit with a non-zero argument.
fn exit_fails(text: &str) -> bool {
    let mut words = text.split_whitespace();
    if words.next() != Some("exit") {
        return false;
    }
    match words.next() {
        None => true,
        Some(arg) => arg != "0",
    }
}

/// Adjust `depth` by the group brackets `(`, `{`, `)`, `}` in
/// `text` that sit outside quotes.
fn group_depth(text: &str, depth: &mut i32) {
    let b = text.as_bytes();
    let (mut sq, mut dq) = (false, false);
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'\\' if !sq => {
                i += 2;
                continue;
            }
            b'\'' if !dq => sq = !sq,
            b'"' if !sq => dq = !dq,
            b'(' | b'{' if !sq && !dq => *depth += 1,
            b')' | b'}' if !sq && !dq => *depth -= 1,
            _ => {}
        }
        i += 1;
    }
}

/// The first command word of a statement, past `!`/`env`/a leading
/// `if`/`do`, assignments and `then`/`else`/`elif` -- the word that
/// decides whether the statement opens a `case` (#1675 follow-up).
/// Named apart from `command_word`: no basename reduction, and it
/// looks past a leading `if`/`do`/`then`/`else`/`elif` and inside a
/// leading `(` (a `case` there still opens a pattern list). When
/// `pattern_pos` holds, a leading word ending in `)` is a `case`
/// pattern, not a command, so `*) case ...` still yields `case`.
fn strip_command_word(stmt: &str, pattern_pos: bool) -> Option<&str> {
    let words = stmt_words(stmt);
    let raw: Vec<&str> = stmt.split_whitespace().collect();
    let mut i = 0;
    while i < words.len() {
        let word = words[i];
        if word.is_empty()
            || word == "!"
            || word == "env"
            || word == "if"
            || word == "do"
            || matches!(word, "then" | "else" | "elif")
            || is_assignment(word)
            || (pattern_pos && raw.get(i).is_some_and(|r| r.ends_with(')')))
        {
            i += 1;
            continue;
        }
        break;
    }
    words.get(i).copied()
}

/// Raw words of a statement with byte offsets and whether each
/// starts inside single or double quotes.
/// Words are whitespace-delimited; a word starting inside quotes
/// is prose, not a command.
fn strip_words(stmt: &str) -> Vec<(usize, usize, bool)> {
    let b = stmt.as_bytes();
    let mut words: Vec<(usize, usize, bool)> = Vec::new();
    let (mut sq, mut dq) = (false, false);
    let mut i = 0;
    while i < b.len() {
        while i < b.len() && b[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= b.len() {
            break;
        }
        let start = i;
        let in_quotes = sq || dq;
        let mut escaped = false;
        while i < b.len() {
            if b[i].is_ascii_whitespace() && !escaped {
                break;
            }
            if escaped {
                escaped = false;
                i += 1;
                continue;
            }
            match b[i] {
                b'\\' if !sq => escaped = true,
                b'\'' if !dq => sq = !sq,
                b'"' if !sq => dq = !dq,
                _ => {}
            }
            i += 1;
        }
        words.push((start, i, in_quotes));
    }
    words
}

/// A word with brace-group decoration and statement separators
/// stripped, for keyword matching. A `%` word
/// is a macro, not shell, so it is left alone.
fn strip_trim(w: &str) -> &str {
    if w.starts_with('%') {
        w
    } else {
        w.trim_matches(|c| matches!(c, '(' | ')' | '{' | '}' | ';'))
    }
}

/// The index just after the last `;`/`&`/`|` outside quotes in
/// `w`, or 0 if there is none: the word after
/// that separator starts a new command, so `hi;if` carries an
/// `if` in command position.
fn after_last_separator(w: &str) -> usize {
    let b = w.as_bytes();
    let (mut sq, mut dq) = (false, false);
    let mut escaped = false;
    let mut last = 0usize;
    let mut i = 0;
    while i < b.len() {
        if escaped {
            escaped = false;
            i += 1;
            continue;
        }
        match b[i] {
            b'\\' if !sq => escaped = true,
            b'\'' if !dq => sq = !sq,
            b'"' if !sq => dq = !dq,
            b';' | b'&' | b'|' if !sq && !dq => last = i + 1,
            _ => {}
        }
        i += 1;
    }
    last
}

/// Whether the word at `idx` in `words` is in command position:
/// the first command word, or one after a
/// separator (`;`, `&&`, `||`, `|`, `&`), after `then`/`else`/
/// `elif`/`do`, after a `(` or a word ending in `)` (a case
/// pattern or a subshell close). `first_idx` is the index of the
/// first command word, or `None`.
fn strip_in_command_position(
    words: &[(usize, usize, bool)],
    stmt: &str,
    idx: usize,
    first_idx: Option<usize>,
) -> bool {
    if Some(idx) == first_idx {
        return true;
    }
    if idx == 0 {
        return false;
    }
    let (pstart, pend, _) = words[idx - 1];
    let (start, _, _) = words[idx];
    let prev_raw = &stmt[pstart..pend];
    let prev_trim = strip_trim(prev_raw);
    stmt[pend..start].contains([';', '&', '|'])
        || prev_raw.ends_with([';', '&', '|'])
        || (prev_raw.ends_with(')') && !prev_raw.starts_with('$'))
        || matches!(prev_trim, "then" | "else" | "elif" | "do")
        || prev_raw == "("
}

/// The byte offsets of every `case` word in command position
/// in a statement, in order (#1675; #1704: a statement can
/// carry more than one `case` word, and each is tracked).
/// The first command word follows
/// `strip_command_word`'s skips (`!`, `env`, `if`, `do`,
/// `then`/`else`/`elif`, assignments, and -- at pattern position
/// -- a word ending in `)`); a later `case` counts after a
/// separator, `then`/`else`/`elif`/`do`, a `(` or a word ending in
/// `)` (a case pattern or a subshell close), mirroring
/// `manual_strip_keywords`. A `case` buried after a `;` still
/// opens a pattern list: `split_statements` does not cut there
/// while parens are open, so the first command word alone misses
/// it and its pattern `)` drains the paren depth.
fn manual_strip_cases(stmt: &str, pattern_pos: bool) -> Vec<usize> {
    let mut out = Vec::new();
    let words = strip_words(stmt);
    // Index of the first command word, mirroring
    // `strip_command_word`'s skips.
    let mut first_idx: Option<usize> = None;
    for (idx, (start, end, in_quotes)) in words.iter().enumerate() {
        if *in_quotes {
            continue;
        }
        let raw = &stmt[*start..*end];
        let word = strip_trim(raw);
        if word.is_empty()
            || word == "!"
            || word == "env"
            || word == "if"
            || word == "do"
            || matches!(word, "then" | "else" | "elif")
            || is_assignment(word)
            || (pattern_pos && raw.ends_with(')'))
        {
            continue;
        }
        first_idx = Some(idx);
        break;
    }
    for (idx, (start, end, in_quotes)) in words.iter().enumerate() {
        if *in_quotes {
            continue;
        }
        let raw = &stmt[*start..*end];
        // At a case pattern position a word ending in `)` is a
        // pattern, not the `case` keyword.
        if pattern_pos && raw.ends_with(')') {
            continue;
        }
        // A `case` glued to a separator (`hi;case`, `;case`): the
        // word after the last separator is the command.
        let kw_off = after_last_separator(raw);
        let kw_raw = &raw[kw_off..];
        let word = strip_trim(kw_raw);
        if word == "case" {
            // Glued to a separator, it opens a command by itself.
            if kw_off > 0 || strip_in_command_position(&words, stmt, idx, first_idx) {
                let off = start + kw_off + kw_raw.find("case").unwrap_or(0);
                out.push(off);
            }
            continue;
        }
        // A `case` glued to a command-substitution opener
        // (`x=$(case`, `echo $(case`): the `case` is the first
        // command inside the substitution, so it opens a pattern
        // list even though no whitespace-delimited word is `case`.
        // A `case` after anything else in the
        // substitution (`$(foo case`) is an argument, not a
        // command, so only the glued form counts.
        if let Some(off) = subst_case_offset(raw) {
            out.push(start + off);
        }
    }
    out
}

/// The byte offset of a `case` word glued to a
/// command-substitution opener inside `word` (`x=$(case`,
/// `echo $(case`), or `None`. Only the glued form counts:
/// a `case` after anything else in the substitution is an
/// argument, not a command. `$((` is arithmetic, not a
/// substitution, so `$(` followed by `(` never matches. Quotes
/// hide their content the way `strip_words` hides it.
fn subst_case_offset(word: &str) -> Option<usize> {
    let b = word.as_bytes();
    let (mut sq, mut dq) = (false, false);
    let mut escaped = false;
    let mut i = 0;
    while i < b.len() {
        if escaped {
            escaped = false;
            i += 1;
            continue;
        }
        match b[i] {
            b'\\' if !sq => escaped = true,
            b'\'' if !dq => sq = !sq,
            b'"' if !sq => dq = !dq,
            b'$' if !sq
                && !dq
                && b.get(i + 1) == Some(&b'(')
                && b[i + 2..].starts_with(b"case")
                && b.get(i + 6).is_none_or(|c| {
                    matches!(
                        c,
                        b';' | b'|' | b'&' | b'(' | b')' | b'{' | b'}' | b'<' | b'>'
                    )
                }) =>
            {
                return Some(i + 2);
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Every `if`/`fi` word in command position in a statement, with
/// the byte offset its word starts at, for the manual-strip scan.
/// The first command word follows
/// `effective_keyword`'s skips (`!`, `env`, `do`, `then`/`else`/
/// `elif`, assignments) but looks inside a leading `(` instead of
/// stopping there, so `( if ...` still yields its `if`. Later
/// `if`/`fi` words count when they open a command: after a
/// separator (`;`, `&&`, `||`, `|`, `&`), after `then`/`else`/
/// `elif`/`do`, after a `(` or a word ending in `)` (a `case`
/// pattern or a subshell close), or after a word ending in a
/// separator. A keyword glued to a separator (`hi;if`, `;if`)
/// counts too: the separator ends the previous command. When
/// `pattern_pos` holds, a word ending in `)` is a `case` pattern
/// (`if)`, `fi)`), not a keyword. Words starting inside quotes
/// never count -- `echo "a; if b"` is prose, not a command.
/// Offsets point at the trimmed word, so a glued `(if` counts the
/// `(` before it.
fn manual_strip_keywords(stmt: &str, pattern_pos: bool) -> Vec<(usize, bool)> {
    let words = strip_words(stmt);
    // Index of the first command word, mirroring
    // `effective_keyword`'s skips.
    let mut first_idx: Option<usize> = None;
    for (idx, (start, end, in_quotes)) in words.iter().enumerate() {
        if *in_quotes {
            continue;
        }
        let raw = &stmt[*start..*end];
        let word = strip_trim(raw);
        if word.is_empty()
            || word == "!"
            || word == "env"
            || word == "do"
            || matches!(word, "then" | "else" | "elif")
            || is_assignment(word)
            || (pattern_pos && raw.ends_with(')'))
        {
            continue;
        }
        first_idx = Some(idx);
        break;
    }
    let mut out = Vec::new();
    for (idx, (start, end, in_quotes)) in words.iter().enumerate() {
        if *in_quotes {
            continue;
        }
        let raw = &stmt[*start..*end];
        // At a case pattern position a word ending in `)` is a
        // pattern (`if)`, `fi)`), not a keyword.
        if pattern_pos && raw.ends_with(')') {
            continue;
        }
        // A keyword glued to a separator (`hi;if`, `;if`): the
        // word after the last separator is the command.
        let kw_off = after_last_separator(raw);
        let kw_raw = &raw[kw_off..];
        let word = strip_trim(kw_raw);
        if word != "if" && word != "fi" {
            continue;
        }
        // Glued to a separator, it opens a command by itself.
        let in_command_position =
            kw_off > 0 || strip_in_command_position(&words, stmt, idx, first_idx);
        if !in_command_position {
            continue;
        }
        // Offset of the trimmed word inside its raw word (past
        // any glued separator).
        let off = start + kw_off + kw_raw.find(word).unwrap_or(0);
        out.push((off, word == "if"));
    }
    out
}

/// The byte offset of the standalone word `word` in `text` at or
/// after `from`, outside quotes, and at parenthesis depth `depth`
/// (`None` matches any depth), together with the depth there, or
/// `None` (#1675 follow-up: the `in` opening a `case` pattern list,
/// found after the `case` word at the same depth, so an `in` inside
/// `$(...)` does not match).
fn word_offset(text: &str, word: &str, from: usize, depth: Option<i32>) -> Option<(usize, i32)> {
    let b = text.as_bytes();
    let w = word.as_bytes();
    let (mut sq, mut dq) = (false, false);
    let mut escaped = false;
    let mut paren: i32 = 0;
    let boundary = |c: u8| {
        c.is_ascii_whitespace()
            || matches!(
                c,
                b';' | b'|' | b'&' | b'(' | b')' | b'{' | b'}' | b'<' | b'>'
            )
    };
    let mut i = 0;
    while i < b.len() {
        if escaped {
            escaped = false;
            i += 1;
            continue;
        }
        match b[i] {
            b'\\' if !sq => escaped = true,
            b'\'' if !dq => sq = !sq,
            b'"' if !sq => dq = !dq,
            b'(' if !sq && !dq => paren += 1,
            b')' if !sq && !dq => paren -= 1,
            _ => {}
        }
        if !sq && !dq && i >= from && depth.is_none_or(|d| d == paren) {
            let at_start = i == 0 || boundary(b[i - 1]);
            let after = b.get(i + w.len());
            if at_start && b[i..].starts_with(w) && after.is_none_or(|c| boundary(*c)) {
                return Some((i, paren));
            }
        }
        i += 1;
    }
    None
}

/// Whether `text` ends inside an open single or double quote.
fn quote_open(text: &str) -> bool {
    let b = text.as_bytes();
    let (mut sq, mut dq) = (false, false);
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'\\' if !sq => {
                i += 2;
                continue;
            }
            b'\'' if !dq => sq = !sq,
            b'"' if !sq => dq = !dq,
            _ => {}
        }
        i += 1;
    }
    sq || dq
}

/// The delimiter of a here-document opened on `text`, if any: an
/// unquoted `<<` (not `<<<`) followed by an optional `-`, optional
/// quoting and a delimiter word.
fn heredoc_delimiter(text: &str) -> Option<String> {
    let b = text.as_bytes();
    let (mut sq, mut dq) = (false, false);
    let mut i = 0;
    while i + 1 < b.len() {
        match b[i] {
            b'\\' if !sq => {
                i += 2;
                continue;
            }
            b'\'' if !dq => sq = !sq,
            b'"' if !sq => dq = !dq,
            b'<' if !sq && !dq && b[i + 1] == b'<' && b.get(i + 2) == Some(&b'<') => {
                // A herestring (`<<<`) is not a heredoc: skip
                // the whole run of `<`, so the second `<` is not
                // re-read as a fresh `<<`.
                while b.get(i) == Some(&b'<') {
                    i += 1;
                }
                continue;
            }
            b'<' if !sq && !dq && b[i + 1] == b'<' && b.get(i + 2) != Some(&b'<') => {
                let mut j = i + 2;
                if b.get(j) == Some(&b'-') {
                    j += 1;
                }
                while b.get(j).map(|c| *c == b' ' || *c == b'\t').unwrap_or(false) {
                    j += 1;
                }
                // Like the silent scan: a backslash quotes the
                // first delimiter character (`<<\EOF`), and `.`
                // and `-` are ordinary delimiter characters
                // (`<<END-OF-TEST`, `<<OUT.LOG`).
                if matches!(b.get(j), Some(b'\'') | Some(b'"') | Some(b'\\')) {
                    j += 1;
                }
                let start = j;
                while b
                    .get(j)
                    .map(|c| c.is_ascii_alphanumeric() || matches!(*c, b'_' | b'.' | b'-'))
                    .unwrap_or(false)
                {
                    j += 1;
                }
                if j > start {
                    return Some(text[start..j].to_string());
                }
                return None;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Every here-document delimiter opened on `text`, in order:
/// one line can open several (`cat <<A <<B`), and the bodies
/// follow in that order. A `<<` without a delimiter word
/// is skipped and the scan continues.
fn heredoc_delimiters(text: &str) -> Vec<String> {
    let b = text.as_bytes();
    let (mut sq, mut dq) = (false, false);
    let mut i = 0;
    let mut out = Vec::new();
    while i + 1 < b.len() {
        match b[i] {
            b'\\' if !sq => {
                i += 2;
                continue;
            }
            b'\'' if !dq => sq = !sq,
            b'"' if !sq => dq = !dq,
            b'<' if !sq && !dq && b[i + 1] == b'<' && b.get(i + 2) == Some(&b'<') => {
                // A herestring (`<<<`) is not a heredoc: skip
                // the whole run of `<`, so the second `<` is not
                // re-read as a fresh `<<`.
                while b.get(i) == Some(&b'<') {
                    i += 1;
                }
                continue;
            }
            b'<' if !sq && !dq && b[i + 1] == b'<' && b.get(i + 2) != Some(&b'<') => {
                let mut j = i + 2;
                if b.get(j) == Some(&b'-') {
                    j += 1;
                }
                while b.get(j).map(|c| *c == b' ' || *c == b'\t').unwrap_or(false) {
                    j += 1;
                }
                if matches!(b.get(j), Some(b'\'') | Some(b'"') | Some(b'\\')) {
                    j += 1;
                }
                let start = j;
                while b
                    .get(j)
                    .map(|c| c.is_ascii_alphanumeric() || matches!(*c, b'_' | b'.' | b'-'))
                    .unwrap_or(false)
                {
                    j += 1;
                }
                if j > start {
                    out.push(text[start..j].to_string());
                }
                i = j;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    out
}

/// Whether the `||` fallback (the statements after the runner)
/// absorbs the runner's failure: it masks when it neither re-runs a
/// runner, nor defers the verdict to a variable it assigns, nor can
/// itself fail - except that an explicit `exit 0` in the fallback
/// masks outright. A group fallback may span following commands;
/// its statements join the analysis until the group closes. The
/// verdict reads leaf statements (group interiors split on `;`,
/// `&&` and `||`): an `exit` leaf with a non-zero or bare argument
/// fails, an `exit 0` leaf masks, and a trailing `false` fails.
fn fallback_masks(fallback: &[Stmt], following: &[CmdLine]) -> bool {
    if fallback.iter().any(|s| runner_of(&s.text).is_some()) {
        return false;
    }
    let defers = fallback
        .first()
        .map(|f| {
            let t = clean_stmt(&f.text);
            let t = ["export ", "local ", "readonly ", "declare "]
                .iter()
                .find_map(|p| t.strip_prefix(p))
                .unwrap_or(t);
            is_assignment(t.split_whitespace().next().unwrap_or(""))
        })
        .unwrap_or(false);
    if defers {
        return false;
    }
    if fallback.iter().any(|s| {
        let t = clean_stmt(&s.text);
        t == "false" || t.starts_with("false ")
    }) {
        return false;
    }
    let mut stmts: Vec<&Stmt> = fallback.iter().collect();
    let mut depth = 0i32;
    for s in fallback {
        group_depth(&s.text, &mut depth);
    }
    let mut fi = 0;
    while depth > 0 && fi < following.len() {
        for s in &following[fi].stmts {
            group_depth(&s.text, &mut depth);
            stmts.push(s);
            if depth <= 0 {
                break;
            }
        }
        fi += 1;
    }
    let mut leaves: Vec<String> = Vec::new();
    for s in &stmts {
        for part in clean_stmt(&s.text).split(';') {
            for leaf in part.split("&&").flat_map(|x| x.split("||")) {
                leaves.push(
                    leaf.trim()
                        .trim_start_matches(['(', '{', ' '])
                        .trim_end_matches([')', '}', ' '])
                        .to_string(),
                );
            }
        }
    }
    if leaves.iter().any(|l| exit_fails(l)) {
        return false;
    }
    if leaves
        .iter()
        .any(|l| l == "exit 0" || l.starts_with("exit 0 "))
    {
        return true;
    }
    let last_false = leaves
        .last()
        .map(|l| l == "false" || l.starts_with("false "))
        .unwrap_or(false);
    !last_false
}

/// The `&&`-arm mask forms: `&& exit 0`, `&& echo`, `&& :`,
/// `&& true` after a runner.
fn and_mask_form(text: &str) -> bool {
    let t = clean_stmt(text);
    t == "exit 0"
        || t.starts_with("exit 0 ")
        || matches!(command_word(t).as_deref(), Some("echo" | ":" | "true"))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LineKind {
    If,
    ElseLike,
    Endif,
    Blank,
    Closing,
    Command,
}

/// `text` opens with the directive `kw` at a word boundary.
fn directive(text: &str, kw: &str) -> bool {
    text == kw
        || text
            .strip_prefix(kw)
            .map(|rest| rest.starts_with([' ', '\t']))
            .unwrap_or(false)
}

/// One command logical line of a shell section, with its conditional
/// arm path (the `(if, arm)` stack enclosing it).
struct CmdLine {
    lineno: u32,
    text: String,
    stmts: Vec<Stmt>,
    arm_path: Vec<(u32, u32)>,
}

/// Whether a command after `s` in the same section can run in a
/// configuration where `s` runs: every conditional enclosing `s`
/// either does not enclose the later command, or encloses it in the
/// same arm.
fn arm_compatible(s: &[(u32, u32)], later: &[(u32, u32)]) -> bool {
    s.iter()
        .all(|(id, arm)| match later.iter().find(|(oid, _)| oid == id) {
            None => true,
            Some((_, other)) => other == arm,
        })
}

fn soundness_hits(
    lines: &[BodyLine],
    cmake_kf: bool,
    build_testing_on: bool,
    install_post_nil: bool,
) -> Vec<SoundnessHit> {
    let mut hits = Vec::new();
    let mut ctest_fired = false;
    let mut start = 0;
    while start < lines.len() {
        let instance = lines[start].instance;
        let mut end = start;
        while end < lines.len() && lines[end].instance == instance {
            end += 1;
        }
        soundness_block(
            &lines[start].section,
            &lines[start..end],
            cmake_kf,
            build_testing_on,
            install_post_nil,
            &mut ctest_fired,
            &mut hits,
        );
        start = end;
    }
    hits.sort_by_key(|h| h.lineno);
    hits
}

/// A bundled `set` option token ending in `o` (`-euo`, `+eo`): a single
/// leading sign, ASCII option letters only after it, and a trailing `o`.
/// The exact `-o`/`+o` forms are matched by the caller, not here.
fn is_bundled_o(tok: &str, sign: char) -> bool {
    tok.len() > 2
        && tok.starts_with(sign)
        && !tok.starts_with("--")
        && tok.ends_with('o')
        && tok[1..].chars().all(|c| c.is_ascii_alphabetic())
}

fn soundness_block(
    section: &str,
    phys: &[BodyLine],
    cmake_kf: bool,
    build_testing_on: bool,
    install_post_nil: bool,
    ctest_fired: &mut bool,
    hits: &mut Vec<SoundnessHit>,
) {
    // Build logical lines from the physical ones. A conditional
    // directive stands alone and never joins a continuation. A
    // logical line continues while it ends in a backslash, in a
    // binary operator (`||`, `&&`, `|`) or inside an open quote.
    // Lines inside a here-document are content, not commands, and
    // are recorded as blank lines.
    let mut logicals: Vec<(u32, String)> = Vec::new();
    let mut cur: Option<(u32, String)> = None;
    let mut heredoc: Option<String> = None;
    for p in phys {
        let t = p.text.trim();
        if let Some(delim) = &heredoc {
            logicals.push((p.lineno, String::new()));
            if t == delim.as_str() {
                heredoc = None;
            }
            continue;
        }
        if directive(t, "%endif")
            || directive(t, "%else")
            || directive(t, "%elif")
            || t.starts_with("%if")
        {
            logicals.push((p.lineno, t.to_string()));
            continue;
        }
        let (ln, mut acc) = cur.take().unwrap_or((p.lineno, String::new()));
        acc.push_str(&p.text);
        let stripped = match comment_start_pos(&acc) {
            Some(i) => acc[..i].to_string(),
            None => acc,
        };
        let st = stripped.trim_end().to_string();
        let trailing = st.chars().rev().take_while(|c| *c == '\\').count();
        if trailing % 2 == 1 {
            let mut a = st;
            a.pop();
            cur = Some((ln, a));
        } else if st.ends_with('|') || st.ends_with("&&") || quote_open(&st) {
            cur = Some((ln, st));
        } else {
            if heredoc.is_none() {
                heredoc = heredoc_delimiter(&st);
            }
            logicals.push((ln, st.trim().to_string()));
        }
    }
    if let Some((ln, acc)) = cur {
        logicals.push((ln, acc.trim().to_string()));
    }

    // Classify the lines and record each command's arm path.
    let mut kinds: Vec<LineKind> = Vec::with_capacity(logicals.len());
    let mut cmds: Vec<CmdLine> = Vec::new();
    let mut stack: Vec<(u32, u32)> = Vec::new();
    let mut next_if = 0u32;
    for (ln, text) in &logicals {
        let kind = if text.is_empty() {
            LineKind::Blank
        } else if directive(text, "%endif") {
            LineKind::Endif
        } else if directive(text, "%else") || directive(text, "%elif") {
            LineKind::ElseLike
        } else if text.starts_with("%if") {
            LineKind::If
        } else if text.starts_with(['}', ')']) || matches!(text.as_str(), "fi" | "done" | "esac") {
            LineKind::Closing
        } else {
            LineKind::Command
        };
        match kind {
            LineKind::If => {
                stack.push((next_if, 0));
                next_if += 1;
            }
            LineKind::ElseLike => {
                if let Some(top) = stack.last_mut() {
                    top.1 += 1;
                }
            }
            LineKind::Endif => {
                stack.pop();
            }
            LineKind::Command => cmds.push(CmdLine {
                lineno: *ln,
                text: text.clone(),
                stmts: split_statements(text, 0),
                arm_path: stack.clone(),
            }),
            _ => {}
        }
        kinds.push(kind);
    }

    // `negated-command-not-last`, in every shell section.
    for (ci, c) in cmds.iter().enumerate() {
        if !c.text.starts_with("! ") {
            continue;
        }
        // (a) no `||`, `&&` or `;` follows the negation on the line.
        if c.stmts
            .iter()
            .any(|s| matches!(s.op, Op::And | Op::Or | Op::Semi))
        {
            continue;
        }
        // (b) the next command does not read `$?`.
        let reads_status = cmds
            .get(ci + 1)
            .map(|n| n.text.contains("$?") || n.text.contains("${?}"))
            .unwrap_or(false);
        if reads_status {
            continue;
        }
        // (c) it is not the last command of a function body or a
        // subshell: the next content line closes the body.
        let span_tail = {
            let pos = logicals.iter().position(|(ln, _)| *ln == c.lineno);
            let mut tail = false;
            if let Some(pos) = pos {
                for kind in &kinds[pos + 1..] {
                    match kind {
                        LineKind::Blank | LineKind::If | LineKind::ElseLike | LineKind::Endif => {
                            continue;
                        }
                        LineKind::Closing => {
                            tail = true;
                            break;
                        }
                        LineKind::Command => break,
                    }
                }
            }
            tail
        };
        if span_tail {
            continue;
        }
        // (d) a later command may run.
        let later = (section == "install" && !install_post_nil)
            || cmds[ci + 1..]
                .iter()
                .any(|o| arm_compatible(&c.arm_path, &o.arm_path));
        if !later {
            continue;
        }
        hits.push(SoundnessHit {
            lineno: c.lineno,
            level: Level::Warning,
            kind: SoundnessKind::NegatedCommandNotLast,
            detail: c.text.clone(),
        });
    }

    if section != "check" {
        return;
    }

    // Runner kinds that also run unmasked in this section: a mask
    // on them is informational (the plain run still gates).
    let mut unmasked: Vec<Runner> = Vec::new();
    for c in &cmds {
        for (i, s) in c.stmts.iter().enumerate() {
            if let Some(kind) = runner_of(&s.text) {
                let last = i + 1 == c.stmts.len();
                let clean_line = c.stmts.iter().all(|x| !matches!(x.op, Op::Or | Op::Pipe));
                if last && clean_line && !unmasked.contains(&kind) {
                    unmasked.push(kind);
                }
            }
        }
    }

    let last_cmd = cmds.last().map(|c| c.lineno);
    let mut flat = 0usize;
    let mut pipefail_before: Option<usize> = None;
    // Flat statement positions, for the pipefail/PIPESTATUS tests.
    let mut positions: Vec<Vec<usize>> = Vec::with_capacity(cmds.len());
    for c in &cmds {
        let mut row = Vec::with_capacity(c.stmts.len());
        for s in &c.stmts {
            // `set -o pipefail` enables protection; `set +o
            // pipefail` disables it again (and a later `-o`
            // re-enables). Bundled forms count the same way: a
            // token ending in `o` (`-euo`) enables when the next
            // word is `pipefail`, and an attached `-*opipefail`
            // token enables on its own; the `+o` forms disable
            // symmetrically. A bare `pipefail` mention is neither.
            // A `--` ends option scanning: words after it are operands, not options.
            if command_word(&s.text).as_deref() == Some("set") {
                let mut prev = "";
                for tok in s.text.split_whitespace().skip(1) {
                    // Words after `--` are operands, not options.
                    if tok == "--" {
                        break;
                    }
                    if tok == "pipefail" {
                        if (prev == "-o" || is_bundled_o(prev, '-')) && pipefail_before.is_none() {
                            pipefail_before = Some(flat);
                        } else if prev == "+o" || is_bundled_o(prev, '+') {
                            pipefail_before = None;
                        }
                    } else if let Some(pre) = tok.strip_suffix("pipefail") {
                        if pre == "-o" || is_bundled_o(pre, '-') {
                            if pipefail_before.is_none() {
                                pipefail_before = Some(flat);
                            }
                        } else if pre == "+o" || is_bundled_o(pre, '+') {
                            pipefail_before = None;
                        }
                    }
                    prev = tok;
                }
            }
            row.push(flat);
            flat += 1;
        }
        positions.push(row);
    }
    let pipestatus_after = |pos: usize, cmds: &[CmdLine]| {
        let mut seen = 0usize;
        for c in cmds {
            for s in &c.stmts {
                if seen > pos && s.text.contains("PIPESTATUS") {
                    return true;
                }
                seen += 1;
            }
        }
        false
    };

    for (ci, c) in cmds.iter().enumerate() {
        // `check-exit-status-masked`.
        let mut fired = false;
        // A `||` chain is analysed once, at its first runner: later
        // runner segments are retries of the same chain, and their
        // own fallback slice is not a separate mask.
        let mut or_subject = false;
        for (i, s) in c.stmts.iter().enumerate() {
            if matches!(s.op, Op::Start | Op::Semi) {
                or_subject = false;
            }
            let Some(kind) = runner_of(&s.text) else {
                continue;
            };
            if s.op == Op::Or && or_subject {
                continue;
            }
            if unmasked.contains(&kind) {
                continue;
            }
            let Some(next) = c.stmts.get(i + 1) else {
                continue;
            };
            match next.op {
                Op::Or => {
                    or_subject = true;
                    if fallback_masks(&c.stmts[i + 1..], &cmds[ci + 1..]) {
                        fired = true;
                    }
                }
                Op::And => {
                    // A `%ctest` line is never the section's last
                    // command: the macro appends `; cd ..`.
                    let is_ctest = s.text.trim_start().starts_with("%ctest");
                    if and_mask_form(&next.text) && (is_ctest || Some(c.lineno) != last_cmd) {
                        fired = true;
                    }
                }
                _ => {}
            }
            if fired {
                break;
            }
        }
        if fired {
            hits.push(SoundnessHit {
                lineno: c.lineno,
                level: Level::Warning,
                kind: SoundnessKind::CheckExitStatusMasked,
                detail: c.text.clone(),
            });
        }

        // `check-pipeline-status-masked`.
        for (i, s) in c.stmts.iter().enumerate() {
            if s.op != Op::Pipe {
                continue;
            }
            let word = command_word(&s.text);
            let passthrough = matches!(
                word.as_deref(),
                Some("tee" | "cat" | "head" | "tail" | "sed" | "sort")
            );
            if !passthrough {
                continue;
            }
            if !c.stmts[..i].iter().any(|x| runner_of(&x.text).is_some()) {
                continue;
            }
            let pos = positions[ci][i];
            let suppressed =
                pipefail_before.map(|p| p < pos).unwrap_or(false) || pipestatus_after(pos, &cmds);
            if !suppressed {
                hits.push(SoundnessHit {
                    lineno: c.lineno,
                    level: Level::Warning,
                    kind: SoundnessKind::CheckPipelineStatusMasked,
                    detail: c.text.clone(),
                });
            }
            break;
        }

        // `ctest-with-testing-disabled` (once per spec).
        if cmake_kf
            && !build_testing_on
            && !*ctest_fired
            && c.stmts
                .iter()
                .any(|s| runner_of(&s.text) == Some(Runner::Ctest))
        {
            hits.push(SoundnessHit {
                lineno: c.lineno,
                level: Level::Warning,
                kind: SoundnessKind::CtestWithTestingDisabled,
                detail: c.text.clone(),
            });
            *ctest_fired = true;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Differential fixture for the spec-model migration:
    /// the section/tag grammar the deleted reference
    /// regexes encoded, pinned against the typed model reads
    /// that replaced them.
    #[test]
    fn spec_model_section_and_tag_grammar() {
        // Sections: column-zero directive, word boundary, the
        // reference set only.
        assert_eq!(
            spec_section("%package -n foo"),
            Some(("package", " -n foo"))
        );
        assert_eq!(spec_section("%files"), Some(("files", "")));
        assert_eq!(
            spec_section("%triggerin -- foo"),
            Some(("triggerin", " -- foo"))
        );
        assert_eq!(spec_section(" %files"), None);
        assert_eq!(spec_section("%files-foo"), None);
        assert_eq!(spec_section("%description-foo"), None);
        assert_eq!(spec_section("%FILES"), None);
        assert_eq!(spec_section("%conf"), None);
        assert_eq!(spec_section("%sourcelist"), None);
        assert_eq!(spec_section("%generate_buildrequires"), None);

        // Tags: name set, no number, guards on the typed fields.
        let tag = tag_named("Requires(post): foo", &["Requires"]).unwrap();
        assert_eq!(tag.qualifier, Some("post"));
        assert_eq!(tag.value, "foo");
        assert!(tag_named("Requires2: foo", &["Requires"]).is_none());
        assert!(tag_named("Patch0: fix.patch", &["Patch"]).is_none());
        let tag = tag_named("  Vendor : ACME", &["Vendor"]).unwrap();
        assert_eq!(tag.indent, 2);
        assert!(tag.whitespace_before_colon);
        assert_eq!(tag.value, "ACME");
        assert!(tag_named("see https://example.com", &["See"]).is_none());

        // Source/License reads keep their old shapes.
        assert_eq!(source_tag_value("Source0: foo.tar.gz"), Some("foo.tar.gz"));
        assert_eq!(source_tag_value("source: foo.tar.gz"), Some("foo.tar.gz"));
        assert_eq!(source_tag_value("Source%{n}: foo.tar.gz"), None);
        assert_eq!(source_tag_value("Sourcefoo: foo.tar.gz"), None);
        assert_eq!(license_tag_value("license: MIT"), Some("MIT"));
        assert_eq!(license_tag_value("License(fr): MIT"), None);

        // Whitespace before a qualifier (`Requires (post):`)
        // is not the reference grammar at any qualifier-bearing
        // site: the attached spelling fires, the spaced one
        // stays quiet.
        let tag = tag_named("Requires (post): foo", &["Requires"]).unwrap();
        assert!(tag.whitespace_before_qualifier);
        for (spec, check) in [
            ("Name: foo\nPreReq(pre): none\n", "prereq-use"),
            (
                "Name: foo\nRequires(post): foo>=1.0\n",
                "comparison-operator-in-deptoken",
            ),
            (
                "Name: foo\nProvides(x): foo>=1.0\n",
                "comparison-operator-in-deptoken",
            ),
            (
                "Name: foo\nRequires(post): update-desktop-files\n",
                "update-desktop-files-in-requires-post",
            ),
            (
                "Name: foo\nBuildRequires(post): gcc-c++\n\
                 BuildRequires: kf6-extra-cmake-modules\n",
                "redundant-gcc-cxx-with-kf6-extra-cmake-modules",
            ),
        ] {
            assert!(
                has(&run_mini(spec), check),
                "{check} must fire for {spec:?}"
            );
            let spaced = spec.replacen('(', " (", 1);
            assert!(
                !has(&run_mini(&spaced), check),
                "{check} must stay quiet for {spaced:?}"
            );
        }
        // The Summary NBSP exemption likewise: an attached
        // qualifier stays exempt, a spaced one warns.
        assert!(!has(
            &run_mini("Name: foo\nSummary(fr): hot\u{a0} latte\n"),
            "non-break-space"
        ));
        assert!(has(
            &run_mini("Name: foo\nSummary (fr): hot\u{a0} latte\n"),
            "non-break-space"
        ));

        // The remaining tag/directive line readers:
        // exact-case names, a real word boundary, and the
        // column-zero / no-whitespace-before-colon shape the
        // prefix reads encoded.
        let mut check = SpecCheck::new(&config_mini());
        assert!(check.sc_collect_define("%define foo bar"));
        assert_eq!(check.sc_defines, [("foo".to_string(), "bar".to_string())]);
        assert!(!check.sc_collect_define("%definefoo bar"));
        assert!(!check.sc_collect_define("%define\n"));
        assert!(check.sc_collect_define("  %global baz qux"));
        assert!(check.sc_collect_define("%undefine foo"));
        assert!(!check.sc_collect_define("%undefinefoo"));
        check.sc_collect_name_tags("Name: foo");
        assert_eq!(check.sc_main_name.as_deref(), Some("foo"));
        let mut check = SpecCheck::new(&config_mini());
        for line in [
            "Name : foo",
            "name: foo",
            " Name: foo",
            "Name(fr): foo",
            "Name1: foo",
        ] {
            check.sc_collect_name_tags(line);
            assert_eq!(check.sc_main_name, None, "{line:?}");
        }
    }

    /// The Qt collectors (#1659, #1660) track sections through
    /// the spec model's section classification: exact
    /// directive tokens at column zero, matched
    /// case-insensitively over rpm's whole section set, as
    /// `rpmspec` reads them. A macro line that merely starts
    /// with a section word (`%files-foo`, `%description-foo`)
    /// opens no section, while an upper-case spelling
    /// (`%FILES`, `%DESCRIPTION`) opens that section. Plain
    /// `Requires:` counts only in the main or a `%package`
    /// preamble: ending a prose section does not start one, so
    /// a `Requires:` line in a trigger scriptlet body (a shell
    /// heredoc included) or any other section body is not a
    /// dependency.
    #[test]
    fn qt_collectors_follow_spec_section_grammar_1797() {
        fn lines(text: &[&str]) -> Vec<String> {
            text.iter().map(|line| format!("{line}\n")).collect()
        }
        fn requires(text: &[&str]) -> Vec<String> {
            collect_plain_requires(&lines(text)).0
        }
        fn own_uris(text: &[&str]) -> Vec<String> {
            collect_own_qml_uris(&lines(text)).into_iter().collect()
        }

        // Lookalike macro lines open no section: in the main
        // preamble the `Requires:` after one is a dependency,
        // after `%description` it stays prose (a
        // `%package-foo` macro reopens no preamble), and no
        // `%files` section opens either.
        for header in ["%description-foo", "%changelog-foo"] {
            assert_eq!(
                requires(&[header, "Requires: qt6-sql-sqlite"]),
                ["qt6-sql-sqlite"],
                "{header}"
            );
        }
        assert!(requires(&["%description", "%package-foo", "Requires: prose"]).is_empty());
        assert!(own_uris(&["%files-foo", "%{_qt6_qmldir}/org/kde/foo/"]).is_empty());
        // A non-section line ends neither state.
        for header in ["%files-foo", "%description-foo", " %description", " %files"] {
            assert!(
                requires(&["%description", header, "Requires: prose"]).is_empty(),
                "{header}"
            );
            assert_eq!(
                own_uris(&["%files", header, "%{_qt6_qmldir}/org/kde/foo/"]),
                ["org.kde.foo"],
                "{header}"
            );
        }

        // Upper- and mixed-case spellings are the section
        // itself, separate from the lookalikes above.
        for header in ["%DESCRIPTION", "%CHANGELOG", "%DeScRiPtIoN"] {
            assert!(
                requires(&[header, "Requires: qt6-sql-sqlite"]).is_empty(),
                "{header}"
            );
        }
        for header in ["%FILES", "%FiLeS"] {
            assert_eq!(
                own_uris(&[header, "%{_qt6_qmldir}/org/kde/foo/"]),
                ["org.kde.foo"],
                "{header}"
            );
        }
        assert_eq!(
            requires(&[
                "%description",
                "Requires: prose",
                "%PACKAGE -n sub",
                "Requires: subdep",
            ]),
            ["subdep"]
        );

        // The trigger example: a `Requires:` line inside a
        // shell heredoc in a trigger scriptlet contributes
        // nothing and sets no anchor; `rpmspec -q --requires`
        // reports only `/bin/sh` for it.
        let (values, anchor) = collect_plain_requires(&lines(&[
            "%description",
            "desc",
            "%triggerin -- bar",
            "cat <<EOF",
            "Requires: qt6-sql-sqlite",
            "EOF",
        ]));
        assert!(values.is_empty(), "{values:?}");
        assert_eq!(anchor, None);

        // Main and `%package` preambles collect; the prose and
        // body sections between them do not.
        assert_eq!(
            requires(&[
                "Requires: maindep",
                "%description",
                "Requires: prose",
                "%package -n sub",
                "Requires: subdep",
                "%description -n sub",
                "Requires: prose",
            ]),
            ["maindep", "subdep"]
        );

        // Every section in rpm's set, in either case: only
        // `%package` (re)opens a preamble, from the main
        // preamble and after a prose section alike, and only
        // `%files` opens or keeps the files list. The walked
        // set plus the model-only sections (`%conf`,
        // `%sourcelist`, ...) is the whole set.
        let extra = [
            "generate_buildrequires",
            "conf",
            "preuntrans",
            "postuntrans",
            "sepolicy",
            "end",
            "sourcelist",
            "patchlist",
        ];
        for section in SECTION_NAMES
            .iter()
            .chain(RPM_SCRIPTLETS)
            .chain(extra.iter())
        {
            for header in [
                format!("%{section}"),
                format!("%{}", section.to_uppercase()),
            ] {
                let want: &[&str] = if *section == "package" {
                    &["real"]
                } else {
                    &[]
                };
                assert_eq!(
                    requires(&[&header, "Requires: real"]),
                    want,
                    "{header} from the main preamble"
                );
                assert_eq!(
                    requires(&["%description", "Requires: prose", &header, "Requires: real"]),
                    want,
                    "{header} after %description"
                );
                let want_uris: &[&str] = if *section == "files" {
                    &["org.kde.bar", "org.kde.foo"]
                } else {
                    &["org.kde.foo"]
                };
                assert_eq!(
                    own_uris(&[
                        "%files",
                        "%{_qt6_qmldir}/org/kde/foo/",
                        &header,
                        "%{_qt6_qmldir}/org/kde/bar/",
                    ]),
                    want_uris,
                    "{header} after %files"
                );
            }
        }
    }

    /// The Qt collectors read conditional arms and macro
    /// bodies as rpm does, judged against `rpmspec -q`
    /// on minimal specs. A section header inside one
    /// conditional arm does not leak into the sibling arm: the
    /// arm starts from the classes at the opener, and after
    /// `%endif` every arm's ending class is possible (the
    /// collectors read arms as declared). A continued
    /// `%define`/`%global` body is body text, and so is a
    /// multiline macro span opened on a `%define`/`%global`
    /// line (the braced `%{define:`/`%{global:` forms
    /// included): a `%package`/`%files` lookalike or a
    /// `Requires:`/qmldir path spelled there opens and
    /// declares nothing. A bare multiline span
    /// (`%{expand:` on its own line) swallows nothing in
    /// rpm: the lines it covers are live spec text, section
    /// headers, `Requires:` lines, qmldir paths and
    /// conditionals included.
    #[test]
    fn qt_collectors_conditional_arms_and_macro_bodies_1800() {
        fn lines(text: &[&str]) -> Vec<String> {
            text.iter().map(|line| format!("{line}\n")).collect()
        }
        fn requires(text: &[&str]) -> Vec<String> {
            collect_plain_requires(&lines(text)).0
        }
        fn own_uris(text: &[&str]) -> Vec<String> {
            collect_own_qml_uris(&lines(text)).into_iter().collect()
        }
        let entry = "%{_qt6_qmldir}/org/kde/foo/";

        // The review's sibling arm: `%prep` in the first arm
        // ends the preamble there, the `%else` arm starts from
        // the main preamble again, and `rpmspec -q --requires`
        // reports the dependency.
        assert_eq!(
            collect_plain_requires(&lines(&[
                "%if 0",
                "%prep",
                "%else",
                "Requires: qt6-sql-sqlite",
                "%endif",
            ])),
            (vec!["qt6-sql-sqlite".to_string()], Some(4))
        );
        // After `%endif` every arm's ending is possible,
        // whichever arm carries the section header, and a
        // conditional with no `%else` may also not have run.
        for text in [
            vec!["%if 1", "%else", "%prep", "%endif", "Requires: real"],
            vec!["%if 0", "%prep", "%else", "%endif", "Requires: real"],
            vec!["%if 0", "%prep", "%endif", "Requires: real"],
            vec![
                "%description",
                "%if 0",
                "%package -n sub",
                "%endif",
                "Requires: real",
            ],
        ] {
            assert_eq!(requires(&text), ["real"], "{text:?}");
        }
        // But when every arm ends outside the preamble, the
        // line after `%endif` is outside it too.
        assert!(
            requires(&[
                "%if 0",
                "%prep",
                "%else",
                "%description",
                "%endif",
                "Requires: prose",
            ])
            .is_empty()
        );
        assert!(
            own_uris(&[
                "%files",
                "%if 0",
                "%description",
                "%else",
                "%description",
                "%endif",
                entry,
            ])
            .is_empty()
        );
        // `%elif` arms restore the same way, and every
        // conditional form in rpm's family is an opener or a
        // branch; `%elifnarch` is none of them.
        assert_eq!(
            requires(&[
                "%if 0",
                "%prep",
                "%elif 0",
                "%description",
                "%elif 1",
                "Requires: real",
                "%else",
                "Requires: other",
                "%endif",
            ]),
            ["real", "other"]
        );
        for opener in [
            "%if 0",
            "%ifarch x86_64",
            "%ifnarch x86_64",
            "%ifos linux",
            "%ifnos linux",
        ] {
            assert_eq!(
                requires(&[opener, "%prep", "%else", "Requires: real", "%endif"]),
                ["real"],
                "{opener}"
            );
        }
        for branch in ["%elif 1", "%elifarch x86_64", "%elifos linux"] {
            assert_eq!(
                requires(&["%if 0", "%prep", branch, "Requires: real", "%endif"]),
                ["real"],
                "{branch}"
            );
        }
        assert_eq!(
            requires(&[
                "%if 0",
                "%prep",
                "%elifnarch x86_64",
                "Requires: prose",
                "%else",
                "Requires: real",
                "%endif",
            ]),
            ["real"]
        );
        // Nested conditionals restore level by level.
        assert_eq!(
            requires(&[
                "%if 0",
                "%prep",
                "%else",
                "%if 0",
                "%description",
                "%else",
                "Requires: real",
                "%endif",
                "%endif",
            ]),
            ["real"]
        );
        // The sibling arm stands where the opener stood, in a
        // `%package` preamble, in prose and in a trigger
        // scriptlet alike: a `%package` spelled in the first
        // arm reopens no preamble for the second.
        assert_eq!(
            requires(&[
                "%package -n sub",
                "%if 0",
                "%prep",
                "%else",
                "Requires: real",
                "%endif",
            ]),
            ["real"]
        );
        for opener_section in ["%description", "%triggerin -- bar", "%post", "%files"] {
            assert!(
                requires(&[
                    opener_section,
                    "%if 0",
                    "%package ghost",
                    "%else",
                    "Requires: prose",
                    "%endif",
                ])
                .is_empty(),
                "{opener_section}"
            );
        }
        // The files collector's sibling arm likewise.
        assert_eq!(
            own_uris(&["%files", "%if 0", "%description", "%else", entry, "%endif"]),
            ["org.kde.foo"]
        );
        assert!(
            own_uris(&["%description", "%if 0", "%files", "%else", entry, "%endif",]).is_empty()
        );
        // Every section in rpm's set, in either case, as the
        // header inside the first arm: the sibling arm is
        // unaffected, from a preamble, from prose and from
        // `%files` alike.
        let extra = [
            "generate_buildrequires",
            "conf",
            "preuntrans",
            "postuntrans",
            "sepolicy",
            "end",
            "sourcelist",
            "patchlist",
        ];
        for section in SECTION_NAMES
            .iter()
            .chain(RPM_SCRIPTLETS)
            .chain(extra.iter())
        {
            for header in [
                format!("%{section}"),
                format!("%{}", section.to_uppercase()),
            ] {
                assert_eq!(
                    requires(&["%if 0", &header, "%else", "Requires: real", "%endif"]),
                    ["real"],
                    "{header} in arm from preamble"
                );
                assert!(
                    requires(&[
                        "%description",
                        "%if 0",
                        &header,
                        "%else",
                        "Requires: prose",
                        "%endif",
                    ])
                    .is_empty(),
                    "{header} in arm from prose"
                );
                assert_eq!(
                    own_uris(&["%files", "%if 0", &header, "%else", entry, "%endif"]),
                    ["org.kde.foo"],
                    "{header} in arm from files"
                );
                assert!(
                    own_uris(&["%description", "%if 0", &header, "%else", entry, "%endif",])
                        .is_empty(),
                    "{header} in arm from prose, files"
                );
            }
        }
        // Conditional directives are exact-case and may be
        // indented; section headers stay column-zero and
        // case-insensitive inside arms.
        assert!(requires(&["%IF 0", "%prep", "%ELSE", "Requires: prose", "%ENDIF"]).is_empty());
        assert_eq!(
            requires(&["  %if 0", "%PREP", "  %else", "Requires: real", "  %endif",]),
            ["real"]
        );
        assert_eq!(
            requires(&[
                "%description",
                "%if 0",
                "%prep",
                "%else",
                "%PACKAGE -n sub",
                "Requires: real",
                "%endif",
            ]),
            ["real"]
        );
        // An unmatched or duplicated branch is rpm-invalid:
        // collection fails closed from it on.
        assert_eq!(
            requires(&["Requires: real", "%else", "Requires: prose"]),
            ["real"]
        );
        assert_eq!(
            requires(&["Requires: real", "%endif", "Requires: prose"]),
            ["real"]
        );
        assert_eq!(
            requires(&[
                "%if 0",
                "%else",
                "Requires: real",
                "%else",
                "Requires: prose",
                "%endif",
            ]),
            ["real"]
        );

        // The review's continued macro body: in a trigger
        // scriptlet the `%package` line is macro text, the
        // heredoc `Requires:` stays shell, and `rpmspec -q`
        // reports only `/bin/sh`.
        assert_eq!(
            collect_plain_requires(&lines(&[
                "%description",
                "desc",
                "%triggerin -- bar",
                "%define unused \\",
                "%package ghost",
                "cat <<EOF",
                "Requires: qt6-sql-sqlite",
                "EOF",
            ])),
            (Vec::<String>::new(), None)
        );
        // A header, a `Requires:` line or a qmldir path inside
        // a continued `%define`/`%global` body, in any section,
        // opens and declares nothing; the line after the body
        // stands where the definition stood.
        for define in [
            "%define unused \\",
            "%global unused \\",
            "  %define unused \\",
            "%define unused() \\",
            "%define unused foo bar \\",
        ] {
            assert_eq!(
                requires(&[define, "%description", "Requires: real"]),
                ["real"],
                "{define}"
            );
            assert!(
                requires(&[define, "Requires: prose"]).is_empty(),
                "{define}"
            );
            assert!(own_uris(&[define, "%files", entry]).is_empty(), "{define}");
            assert_eq!(
                own_uris(&["%files", define, "%description", entry]),
                ["org.kde.foo"],
                "{define}"
            );
            assert!(own_uris(&["%files", define, entry]).is_empty(), "{define}");
        }
        assert!(
            requires(&[
                "%description",
                "%define unused \\",
                "%package ghost",
                "Requires: prose",
            ])
            .is_empty()
        );
        assert_eq!(
            requires(&[
                "%package -n sub",
                "%define unused \\",
                "%description",
                "Requires: real",
            ]),
            ["real"]
        );
        // Every section spelling inside a continued body, from
        // the preamble, from prose and from `%files`.
        for section in SECTION_NAMES
            .iter()
            .chain(RPM_SCRIPTLETS)
            .chain(extra.iter())
        {
            for header in [
                format!("%{section}"),
                format!("%{}", section.to_uppercase()),
            ] {
                assert_eq!(
                    requires(&["%define unused \\", &header, "Requires: real"]),
                    ["real"],
                    "{header} in macro body from preamble"
                );
                assert!(
                    requires(&[
                        "%description",
                        "%define unused \\",
                        &header,
                        "Requires: prose",
                    ])
                    .is_empty(),
                    "{header} in macro body from prose"
                );
                assert_eq!(
                    own_uris(&["%files", "%define unused \\", &header, entry]),
                    ["org.kde.foo"],
                    "{header} in macro body from files"
                );
                assert!(
                    own_uris(&["%define unused \\", &header, entry]).is_empty(),
                    "{header} in macro body, files from preamble"
                );
            }
        }
        // The body runs while each line continues, and only an
        // odd trailing backslash run continues it: an even run
        // or a backslash before blanks ends the definition, so
        // the header after it is live.
        assert_eq!(
            requires(&[
                "%define unused \\",
                "foo \\",
                "%description \\",
                "bar",
                "Requires: real",
            ]),
            ["real"]
        );
        assert!(requires(&["%define unused \\\\", "%description", "Requires: prose"]).is_empty());
        assert_eq!(
            requires(&["%define unused \\\\\\", "%description", "Requires: real"]),
            ["real"]
        );
        assert!(requires(&["%define unused \\ ", "%description", "Requires: prose"]).is_empty());
        // Only `%define`/`%global` take a continued body; the
        // other parser directives swallow nothing, and their
        // exact-case spellings define nothing.
        for directive in [
            "%undefine unused \\",
            "%bcond_with unused \\",
            "%bcond_without unused \\",
            "%dnl comment \\",
            "%DEFINE unused \\",
        ] {
            assert!(
                requires(&[directive, "%description", "Requires: prose"]).is_empty(),
                "{directive}"
            );
        }
        // A multiline macro span opened on a
        // `%define`/`%global` line is body text the same
        // way, braced definition included; a span opening
        // in a comment swallows nothing, as in rpm.
        assert_eq!(
            requires(&[
                "%define unused %{expand:",
                "%description",
                "}",
                "Requires: real",
            ]),
            ["real"]
        );
        assert!(requires(&["%define unused %{expand:", "Requires: prose", "}"]).is_empty());
        assert!(requires(&["%global unused %{expand:", "Requires: prose", "}"]).is_empty());
        assert!(requires(&["  %define unused %{expand:", "Requires: prose", "}"]).is_empty());
        assert_eq!(
            requires(&["%{define:unused \\", "%description", "}", "Requires: real"]),
            ["real"]
        );
        assert!(requires(&["%{define:unused", "Requires: prose", "}"]).is_empty());
        assert!(requires(&["%{global:unused", "Requires: prose", "}"]).is_empty());
        assert!(own_uris(&["%files", "%define unused %{expand:", entry, "}"]).is_empty());
        assert!(own_uris(&["%files", "%{global:unused", entry, "}"]).is_empty());
        assert!(requires(&["# %{expand:", "%description", "}", "Requires: prose"]).is_empty());
        // A span opened on a continued `%define` body line
        // is definition text too, past the body's end.
        assert!(requires(&["%define unused \\", "%{expand:", "Requires: prose", "}"]).is_empty());
        // A continuation on the line that closes a
        // definition span carries past the closing brace,
        // even when the opener line itself did not continue:
        // the next line is still definition body, so
        // `rpmspec -q --requires` reports only `real`, and
        // the anchor is that first real line. The carried
        // body runs while each line continues; an even
        // trailing backslash run ends it, as in a plain
        // continued body.
        assert_eq!(
            collect_plain_requires(&lines(&[
                "%define unused %{expand:",
                "foo}\\",
                "Requires: qt6-sql-sqlite",
                "Requires: real",
            ])),
            (vec!["real".to_string()], Some(4))
        );
        assert_eq!(
            requires(&[
                "%global unused %{expand:",
                "foo}\\",
                "Requires: qt6-sql-sqlite\\",
                "Requires: alsofake",
                "Requires: real",
            ]),
            ["real"]
        );
        assert_eq!(
            requires(&[
                "%define unused %{expand:",
                "foo}\\\\",
                "Requires: qt6-sql-sqlite",
                "Requires: real",
            ]),
            ["qt6-sql-sqlite", "real"]
        );
        assert_eq!(
            own_uris(&[
                "%files",
                "%define unused %{expand:",
                "foo}\\",
                entry,
                "%{_qt6_qmldir}/org/kde/bar/",
            ]),
            ["org.kde.bar"]
        );
        // A span opened on the carried line is definition
        // text too, and the same closing continuation inside
        // a bare span swallows only the carried line.
        assert_eq!(
            requires(&[
                "%define unused %{expand:",
                "foo}\\",
                "%{expand:",
                "Requires: qt6-sql-sqlite",
                "}",
                "Requires: real",
            ]),
            ["real"]
        );
        assert_eq!(
            requires(&[
                "%{expand:",
                "%define unused %{expand:",
                "foo}\\",
                "Requires: qt6-sql-sqlite",
                "}",
                "Requires: real",
            ]),
            ["real"]
        );

        // A bare multiline span swallows nothing: in the
        // preamble the covered `Requires:` is reported, as
        // `rpmspec -q --requires` reports it, while in
        // `%description` it stays prose.
        assert_eq!(requires(&["%{expand:", "Requires: real", "}"]), ["real"]);
        assert!(requires(&["%description", "%{expand:", "Requires: prose", "}"]).is_empty());
        // A `%package` inside a bare span opens its
        // preamble from any section; the same header inside
        // a span opened on a `%define` line opens nothing.
        for section in [
            "%description",
            "%post",
            "%prep",
            "%triggerin -- bar",
            "%files",
        ] {
            assert_eq!(
                requires(&[
                    section,
                    "%{expand:",
                    "%package ghost",
                    "}",
                    "Requires: real"
                ]),
                ["real"],
                "{section} bare span"
            );
            assert!(
                requires(&[
                    section,
                    "%define unused %{expand:",
                    "%package ghost",
                    "}",
                    "Requires: prose",
                ])
                .is_empty(),
                "{section} define span"
            );
        }
        // In `%files` a qmldir path inside a bare span is
        // present, and a `%files` header inside one opens
        // the list; neither holds for a define-opened span.
        assert_eq!(
            own_uris(&["%files", "%{expand:", entry, "}"]),
            ["org.kde.foo"]
        );
        assert_eq!(
            own_uris(&["%description", "%{expand:", "%files", "}", entry]),
            ["org.kde.foo"]
        );
        assert!(
            own_uris(&[
                "%description",
                "%define unused %{expand:",
                "%files",
                "}",
                entry
            ])
            .is_empty()
        );
        // A conditional inside a bare span is live: its
        // sibling arm restores the opener's classes, in the
        // preamble and in `%files` alike. The same `%else`
        // inside a define-opened span is body text and
        // restores nothing.
        assert_eq!(
            requires(&[
                "%{expand:",
                "%if 0",
                "%prep",
                "%else",
                "Requires: real",
                "%endif",
                "}",
            ]),
            ["real"]
        );
        assert_eq!(
            own_uris(&[
                "%files",
                "%{expand:",
                "%if 0",
                "%description",
                "%else",
                entry,
                "%endif",
                "}",
            ]),
            ["org.kde.foo"]
        );
        assert_eq!(
            requires(&[
                "%if 0",
                "%prep",
                "%{expand:",
                "%else",
                "}",
                "Requires: real",
                "%endif",
            ]),
            ["real"]
        );
        assert!(
            requires(&[
                "%if 0",
                "%prep",
                "%define unused %{expand:",
                "%else",
                "}",
                "Requires: prose",
                "%endif",
            ])
            .is_empty()
        );
        // Nesting discriminates by the inner opener: a
        // define-opened span inside a bare span swallows
        // only its own lines, and a bare span inside a
        // define-opened span stays swallowed.
        assert_eq!(
            requires(&[
                "%{expand:",
                "%define unused %{expand:",
                "Requires: prose",
                "}",
                "Requires: real",
                "}",
            ]),
            ["real"]
        );
        assert_eq!(
            requires(&[
                "%define unused %{expand:",
                "%{expand:",
                "Requires: prose",
                "}",
                "}",
                "Requires: real",
            ]),
            ["real"]
        );
        // The bound: a conditional line inside a continued
        // body is body text (the arm is read as declared, so
        // the definition reads as executed).
        assert_eq!(
            requires(&[
                "%define unused \\",
                "%if 0 \\",
                "%description \\",
                "%endif",
                "Requires: real",
            ]),
            ["real"]
        );
        assert!(
            requires(&[
                "%if 0",
                "%prep",
                "%define unused \\",
                "%else",
                "Requires: prose",
                "%endif",
            ])
            .is_empty()
        );
        // No other line's continuation swallows the next line:
        // a `Requires:` after a continued `Summary:` is a tag
        // of its own, while a plain `Requires:` value's own
        // continuation still joins.
        assert_eq!(requires(&["Summary: x \\", "Requires: real"]), ["real"]);
        assert_eq!(
            requires(&["Requires: foo \\", "    qt6-sql-sqlite"]),
            ["foo     qt6-sql-sqlite"]
        );
    }

    #[test]
    fn e3_copy_docdir_honours_long_target_directory() {
        assert_eq!(
            segment_copy_docdir("cp --target-directory $RPM_BUILD_ROOT%{_docdir}/pkg COPYING"),
            Some("%{_docdir}/pkg".to_string())
        );
        assert_eq!(segment_copy_docdir("cp a b"), None);
    }

    #[test]
    fn e3_scan_comment_text_bounds_bracket_expression() {
        let mut found = Vec::new();
        scan_comment_text("%[foo]", 0, 0, false, &mut found);
        assert!(found.is_empty(), "{found:?}");
    }
    use crate::color::Color;

    fn config_mini() -> Config {
        Config {
            mini_mode: true,
            ..Config::default()
        }
    }

    /// Run `SpecCheck` over `text` as `test.spec`, returning the raw
    /// `(check, rendered line)` pairs. Mini mode keeps the test hermetic
    /// (no `rpm` subprocess, no spec parser).
    fn run_mini(text: &str) -> Vec<(String, String)> {
        run_with(text, &config_mini())
    }

    fn run_with(text: &str, config: &Config) -> Vec<(String, String)> {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.spec");
        std::fs::write(&path, text).unwrap();
        let pkg = SpecPkg::open(&path).unwrap();
        let mut check = SpecCheck::new(config);
        let mut out = Filter::new(config, Color::for_tty(false)).unwrap();
        check.check_spec(&pkg, config, &mut out);
        out.results().to_vec()
    }

    /// Run `SpecCheck` over the spec file at `path`, returning the raw
    /// `(check, rendered line)` pairs.
    fn run_spec_at(path: &Path, config: &Config) -> Vec<(String, String)> {
        let pkg = SpecPkg::open(path).unwrap();
        let mut check = SpecCheck::new(config);
        let mut out = Filter::new(config, Color::for_tty(false)).unwrap();
        check.check_spec(&pkg, config, &mut out);
        out.results().to_vec()
    }

    fn has(results: &[(String, String)], check: &str) -> bool {
        results.iter().any(|(c, _)| c == check)
    }

    fn lines_for(results: &[(String, String)], check: &str) -> Vec<String> {
        results
            .iter()
            .filter(|(c, _)| c == check)
            .map(|(_, l)| l.clone())
            .collect()
    }

    #[test]
    fn comment_start_pos_cases_from_1601() {
        // (line, expected byte position of `#`, None when no comment start)
        let cases: &[(&str, Option<usize>)] = &[
            ("# comment with %{macro}", Some(0)),
            ("cmd arg # comment with %{macro}", Some(8)),
            ("sed -i 'a #text %{macro}' file", None),
            ("echo \"quoted #text %{macro}\"", None),
            ("echo 'single #text %{macro}'", None),
            ("echo it\\'s # comment %{macro}", Some(11)),
            ("echo \"a\\\"b\" # comment %{macro}", Some(12)),
            ("no hash here", None),
            ("#!BuildIgnore: %{macro}", Some(0)),
        ];
        for (line, expected) in cases {
            assert_eq!(comment_start_pos(line), *expected, "line: {line}");
        }
    }

    #[test]
    fn buildarch_noarch_with_continuation_backslash_is_quiet_1600() {
        let results = run_mini("Name: foo\nBuildArch: noarch \\\n");
        assert!(
            !has(&results, "buildarch-instead-of-exclusivearch-tag"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn buildarch_real_arch_still_errors() {
        let results = run_mini("Name: foo\nBuildArch: x86_64\n");
        let lines = lines_for(&results, "buildarch-instead-of-exclusivearch-tag");
        assert_eq!(lines.len(), 1);
        assert!(lines[0].contains("E: buildarch-instead-of-exclusivearch-tag x86_64"));
    }

    #[test]
    fn macro_in_shell_quotes_is_not_a_comment_1601() {
        let results = run_mini("Name: foo\n%prep\nsed -i 's/#%{version}//' file\n");
        assert!(
            !has(&results, "macro-in-comment"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn macro_mention_in_prose_comment_errors_1026() {
        // #442/#482 kept prose mentions quiet; #1026 errors on every
        // unescaped mention: rpm expands it on the comment line, and a
        // multi-line expansion would leak out of the comment.
        let results = run_mini("Name: foo\n# a comment with %{version} inside\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %{version}"),
            "unexpected: {lines:?}"
        );
    }

    #[test]
    fn syntax_keyword_in_prose_comment_stays_quiet_1026() {
        // The dtrx case that motivated #442: prose about the `%files`
        // directive, not a macro mention — spec-syntax keywords are
        // not macros, so this stays quiet.
        let results =
            run_mini("Name: foo\n# License is shipped via %license; drop the dist-info copy\n");
        assert!(
            !has(&results, "macro-in-comment"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn syntax_keyword_families_in_comment_stay_quiet_1176() {
        // Item 1: the keyword list covers the whole spec-syntax
        // families -- filetrigger scriptlets, %caps/%docdir,
        // generate_buildrequires and the conditional family.
        for line in [
            "# the %caps directive is per-file",
            "# docs land in %docdir",
            "# generated by %generate_buildrequires",
            "# runs as %triggerprein",
            "# a %filetriggerin scriptlet",
            "# a %transfiletriggerpostun scriptlet",
            "# under %ifdef it differs",
            "# under %ifndef it differs",
            "# an %ifexpr guard",
            "# the %elifarch branch",
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(!has(&results, "macro-in-comment"), "{line}: {results:?}");
        }
    }

    #[test]
    fn braced_no_arg_comment_forms_1176() {
        // Item 2: a braced keyword mention is as quiet as the bare
        // form, sigils stripped before the consult; a conditional
        // mention of a real macro still errors.
        for line in ["# see %{license}", "# see %{?license}", "# see %{!doc}"] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(!has(&results, "macro-in-comment"), "{line}: {results:?}");
        }
        let results = run_mini("Name: foo\n# see %{?version}\n");
        assert_eq!(
            lines_for(&results, "macro-in-comment").len(),
            1,
            "{results:?}"
        );
        // Item 4: a braced executing directive with no argument
        // does nothing, like the bare form.
        for line in ["# %{define}", "# %{error}", "# %{lua}"] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(!has(&results, "macro-in-comment"), "{line}: {results:?}");
        }
        // Item 5: a lone sigil group names no macro.
        for line in ["# %{?}", "# %{!}"] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(!has(&results, "macro-in-comment"), "{line}: {results:?}");
        }
    }

    #[test]
    fn plain_macro_opening_comment_errors_1026() {
        // #442 warned here (a macro opening the comment looks like a
        // commented-out invocation); #482 kept it quiet; #1026 errors
        // on any unescaped mention, wherever it sits in the comment.
        let results = run_mini("Name: foo\n# %{version} was commented out\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %{version}"),
            "unexpected: {lines:?}"
        );
    }

    #[test]
    fn plain_macro_glued_in_comment_errors_1026() {
        // #442 cases: commented-out code full of plain macros,
        // the deliberate idiom for keeping disabled lines visible.
        // #482 kept it all quiet; #1026 errors on the mentions —
        // commented-out invocations are the hazard, since a multi-line
        // expansion leaks out of the comment.
        for (line, token) in [
            ("# /usr/%{_bindir}/foo", "%{_bindir}"),
            ("# foo-%bar", "%bar"),
            ("#%makeinstall", "%makeinstall"),
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            let lines = lines_for(&results, "macro-in-comment");
            assert_eq!(lines.len(), 1, "{line}: {results:?}");
            assert!(
                lines[0].contains(&format!("E: macro-in-comment {token}")),
                "{line}: {lines:?}"
            );
        }
    }

    #[test]
    fn shell_expansion_in_comment_errors_482() {
        // The hazard the check exists for: rpm executes %(...) while
        // parsing, even inside a comment, in any position.
        let results = run_mini("Name: foo\n# %(touch /tmp/x) was here\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %(touch /tmp/x)"),
            "unexpected: {lines:?}"
        );
        let results = run_mini("Name: foo\n# do not run %(touch /tmp/x) at home\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        // Two live expansions on one line warn twice.
        let results = run_mini("Name: foo\n# %(a) and %(b)\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 2, "{results:?}");
    }

    #[test]
    fn escaped_shell_expansion_in_comment_stays_quiet_482() {
        // %% is the documented escape: rpm leaves it a literal %.
        let results = run_mini("Name: foo\n# %%(touch /tmp/x)\n");
        assert!(
            !has(&results, "macro-in-comment"),
            "unexpected: {results:?}"
        );
        // An odd run still expands (and executes) on the first pass.
        let results = run_mini("Name: foo\n# %%%(touch /tmp/x)\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %%%(touch /tmp/x)"),
            "unexpected: {lines:?}"
        );
    }

    #[test]
    fn lua_and_load_in_comment_errors_482() {
        let results = run_mini("Name: foo\n# %{lua:io.open('/tmp/x','w')}\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %{lua:io.open('/tmp/x','w')}"),
            "unexpected: {lines:?}"
        );
        let results = run_mini("Name: foo\n# %{load:/tmp/defs.macros}\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %{load:/tmp/defs.macros}"),
            "unexpected: {lines:?}"
        );
        // A %(...) inside a Lua body is Lua data, not an rpm expansion:
        // the only finding is the Lua construct itself.
        let results = run_mini("Name: foo\n# %{lua:s = \"%(touch /tmp/x)\"}\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("%{lua:"), "unexpected: {lines:?}");
    }

    #[test]
    fn bare_directives_in_comment_errors_482() {
        // Review on #487 (verified against rpm 4.20.1): rpm also executes
        // the bare directives in a comment — %define/%global define a
        // macro, %undefine removes one, bare %lua runs and bare %load
        // loads a macro file.
        for (line, token) in [
            ("# %define foo 1", "%define foo 1"),
            ("# %global foo 1", "%global foo 1"),
            ("# %undefine foo", "%undefine foo"),
            (
                "# %lua os.execute('touch /tmp/x')",
                "%lua os.execute('touch /tmp/x')",
            ),
            ("# %load /tmp/defs.macros", "%load /tmp/defs.macros"),
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            let lines = lines_for(&results, "macro-in-comment");
            assert_eq!(lines.len(), 1, "{line}: {results:?}");
            assert!(
                lines[0].contains(&format!("E: macro-in-comment {token}")),
                "{line}: {lines:?}"
            );
        }
        // A %define body is stored unexpanded, so a shell expansion in
        // it is part of the one finding, not a second execution.
        let results = run_mini("Name: foo\n# %define foo %(touch /tmp/x)\n");
        assert_eq!(
            lines_for(&results, "macro-in-comment").len(),
            1,
            "{results:?}"
        );
        // %undefine takes a single argument: a later live expansion on
        // the same line still fires on its own.
        let results = run_mini("Name: foo\n# %undefine foo %(touch /tmp/x)\n");
        assert_eq!(
            lines_for(&results, "macro-in-comment").len(),
            2,
            "{results:?}"
        );
    }

    #[test]
    fn braced_directives_in_comment_errors_482() {
        // The braced executing directives fire the same way: they define
        // or undefine a macro, and %{error:...} aborts the parse.
        for token in [
            "%{define:foo 1}",
            "%{global:foo 1}",
            "%{undefine:foo}",
            "%{error:boom}",
        ] {
            let results = run_mini(&format!("Name: foo\n# {token}\n"));
            let lines = lines_for(&results, "macro-in-comment");
            assert_eq!(lines.len(), 1, "{token}: {results:?}");
            assert!(
                lines[0].contains(&format!("E: macro-in-comment {token}")),
                "{token}: {lines:?}"
            );
        }
    }

    #[test]
    fn directive_lookalikes_in_comment_stay_quiet_482() {
        for line in [
            // No argument: the directive does nothing.
            "# %define",
            "# %lua",
            // (A longer name than a directive — %defined, %loader —
            // is a plain macro mention and errors under #1026; see
            // directive_lookalikes_error_as_plain_mentions_1026.)
            // The %license-type exclusions stay quiet (the intended
            // divergence kept per #487).
            "# %license is how the license file is shipped",
            "# %{license:MIT}",
            // Empty braced arguments do not act.
            "# %{define:} and %{error:}",
            // Escaped: %% collapses to a literal %.
            "# %%define foo 1",
            "# %%{error:boom}",
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(!has(&results, "macro-in-comment"), "{line}: {results:?}");
        }
    }

    #[test]
    fn directive_lookalikes_error_as_plain_mentions_1026() {
        // A name that merely starts like a directive is a plain macro
        // reference, and #1026 errors on plain mentions.
        for (line, token) in [
            ("# %defined foo 1", "%defined"),
            ("# %loader /tmp/defs.macros", "%loader"),
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            let lines = lines_for(&results, "macro-in-comment");
            assert_eq!(lines.len(), 1, "{line}: {results:?}");
            assert!(
                lines[0].contains(&format!("E: macro-in-comment {token}")),
                "{line}: {lines:?}"
            );
        }
    }

    #[test]
    fn escaped_bare_directive_errors_inside_expand_482() {
        // One %{expand:...} pass consumes the escape, so the directive
        // goes live inside it, exactly like %%( does.
        let results = run_mini("Name: foo\n# %{expand:%%define foo 1}\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %%define foo 1"),
            "unexpected: {lines:?}"
        );
    }

    #[test]
    fn expand_controls_escaped_expansions_482() {
        // %{expand:...} re-expands its argument: one escape level is
        // consumed, so %%( goes live inside a single expand...
        let results = run_mini("Name: foo\n# %{expand:%%(touch /tmp/x)}\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %%(touch /tmp/x)"),
            "unexpected: {lines:?}"
        );
        // ...but %%%%( survives one expand still escaped.
        let results = run_mini("Name: foo\n# %{expand:%%%%(touch /tmp/x)}\n");
        assert!(
            !has(&results, "macro-in-comment"),
            "unexpected: {results:?}"
        );
        // A direct %(...) inside an expand fires; plain text does not.
        let results = run_mini("Name: foo\n# %{expand:%(touch /tmp/x)}\n");
        assert_eq!(
            lines_for(&results, "macro-in-comment").len(),
            1,
            "{results:?}"
        );
        // #1026: a plain mention inside an expand is expanded like
        // any other, so the mention errors too.
        let results = run_mini("Name: foo\n# %{expand:%{name} plain}\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %{name}"),
            "unexpected: {lines:?}"
        );
        // Escaped Lua inside an expand goes live the same way.
        let results = run_mini("Name: foo\n# %{expand:%%{lua:print(1)}}\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %%{lua:print(1)}"),
            "unexpected: {lines:?}"
        );
    }

    #[test]
    fn wrapped_shell_expansion_in_comment_errors_482() {
        // Other braced constructs expand their argument in place, and
        // conditional branches are expanded even when untaken.
        let results = run_mini("Name: foo\n# %{quote:%(touch /tmp/x)}\n");
        assert_eq!(
            lines_for(&results, "macro-in-comment").len(),
            1,
            "{results:?}"
        );
        let results = run_mini("Name: foo\n# %{!?nosuchmacro:%(touch /tmp/x)}\n");
        assert_eq!(
            lines_for(&results, "macro-in-comment").len(),
            1,
            "{results:?}"
        );
        // %[...] expressions are transparent to a nested expansion.
        let results = run_mini("Name: foo\n# %[%(touch /tmp/x) == \"\"]\n");
        assert_eq!(
            lines_for(&results, "macro-in-comment").len(),
            1,
            "{results:?}"
        );
    }

    #[test]
    fn pure_and_nonexistent_forms_in_comment_stay_quiet_482() {
        // Pure evaluation, inert keywords and forms rpm does not have
        // expand harmlessly or not at all: none of them can execute.
        for line in [
            "# sum %[1+1] and %{expr:2+2}",
            "# home is %{getenv:HOME}",
            "# %{shell:touch /tmp/x} and %{eval:1+1}",
            "# %endif",
            "# conditional %if 0 keyword",
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(!has(&results, "macro-in-comment"), "{line}: {results:?}");
        }
    }

    #[test]
    fn commented_out_invocations_error_1026() {
        // The #1026 motivating shapes: mentions that read as
        // commented-out invocations. The scan is textual — it fires on
        // the mention itself and computes no expansion — so distro
        // macros are caught in mini mode too.
        for (spec, token) in [
            (
                "Name: foo\n# single-flavour application: no %python_subpackages here\n",
                "%python_subpackages",
            ),
            (
                "Name: foo\n%build\n./configure --enable-static\n#%configure --disable-static\n",
                "%configure",
            ),
            (
                "Name: foo\n%check\n# disabled, needs network: %pytest -k online\n",
                "%pytest",
            ),
            ("Name: foo\n%build\n#%cmake ..\n", "%cmake"),
            ("Name: foo\n%build\n#%meson ..\n", "%meson"),
            ("Name: foo\n%build\n#%cargo_build\n", "%cargo_build"),
        ] {
            let results = run_mini(spec);
            let lines = lines_for(&results, "macro-in-comment");
            assert_eq!(lines.len(), 1, "{spec}: {results:?}");
            assert!(
                lines[0].contains(&format!("E: macro-in-comment {token}")),
                "{spec}: {lines:?}"
            );
        }
        // Two plain mentions on one line error twice.
        let results = run_mini("Name: foo\n# a %{name} mention and %version\n");
        assert_eq!(
            lines_for(&results, "macro-in-comment").len(),
            2,
            "{results:?}"
        );
    }

    #[test]
    fn bare_conditional_sigils_error_1176() {
        // Item 3: a bare conditional reference names its macro after
        // the sigil, exactly as the braced form does, so it errors;
        // a keyword after the sigil stays quiet, and a lone sigil
        // names nothing.
        for (line, token) in [
            ("# see %?version for the old spelling", "%?version"),
            ("# see %!version for the old spelling", "%!version"),
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            let lines = lines_for(&results, "macro-in-comment");
            assert_eq!(lines.len(), 1, "{line}: {results:?}");
            assert!(
                lines[0].contains(&format!("E: macro-in-comment {token}")),
                "{line}: {lines:?}"
            );
        }
        for line in ["# a %?license mention", "# a %!files section", "# just %?"] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(!has(&results, "macro-in-comment"), "{line}: {results:?}");
        }
    }

    #[test]
    fn bare_sigil_directives_do_not_execute_1229() {
        // A sigil'd directive name is a conditional reference, not an
        // executing directive: `# %?define ...` defines nothing, so
        // it does not draw the executing-directive finding the bare
        // form draws (bare_directives_in_comment_errors_482).
        for line in ["# %?define foo 1", "# %!global foo 1", "# %?lua print(1)"] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(!has(&results, "macro-in-comment"), "{line}: {results:?}");
        }
    }

    #[test]
    fn nested_effectful_in_conditional_text_errors_1176() {
        // Item 6, settled against rpm output: rpm expands a taken
        // conditional branch's text, so the effectful forms nested
        // in `%{?name:...}` text execute whenever the guard holds;
        // the scan reports them (taken-ness is not decidable from
        // the comment), while plain mentions in the text stay quiet
        // (pinned in conditional_text_and_escapes_stay_quiet_1026).
        for line in [
            "# %{?foo:%{lua:print(1)}}",
            "# %{?foo:%(touch /tmp/x)}",
            "# %{?foo:%{error:boom}}",
            "# %{?foo:%define x 1}",
            "# %{!foo:%{lua:print(1)}}",
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert_eq!(
                lines_for(&results, "macro-in-comment").len(),
                1,
                "{line}: {results:?}"
            );
        }
    }

    #[test]
    fn conditional_text_and_escapes_stay_quiet_1026() {
        for line in [
            // The conditional-with-text form is quiet, and so is a
            // plain mention inside its text.
            "# %{?with_tests:yes} enables the suite",
            "# %{?foo:%bar} legacy toggle",
            // Escapes and prose percent signs are not mentions.
            "# 100%% verified",
            "# 50% of the cases",
            // Spec-syntax keywords are not macros.
            "# %doc marks the documentation",
            "# %files lists the payload",
            // Special comments are skipped whole.
            "#!BuildIgnore: %{version}",
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(!has(&results, "macro-in-comment"), "{line}: {results:?}");
        }
    }

    #[test]
    fn bare_conditional_markers_in_comments() {
        // A bare conditional mention is reported like a plain one:
        // the `?`/`!` marker is stripped before the name is judged,
        // so the marker alone never silences it. The with/without
        // space forms are different: they parse as with-text forms
        // (name plus argument), not bare mentions, and their argument
        // names no macro, so they stay quiet in comments; their live
        // behaviour is pinned by the with-macro tests. Markers under
        // `||` report once per mention.
        for (line, count) in [
            ("# see %{?foo} here", 1),
            ("# see %{!foo} here", 1),
            ("# see %{?with foo} here", 0),
            ("# see %{?without foo} here", 0),
            ("# see %{!?without foo} here", 0),
            ("# %if %{?foo} || %{?bar}", 2),
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert_eq!(
                lines_for(&results, "macro-in-comment").len(),
                count,
                "{line}: {results:?}"
            );
        }
    }

    #[test]
    fn mention_of_later_definition_errors_1026() {
        // The scan is textual and does not track definitions, so a
        // mention of a macro defined further down — or under `%if 0`
        // — errors like any other mention.
        let results = run_mini("Name: foo\n# see %later for details\n%define later 1\n");
        let lines = lines_for(&results, "macro-in-comment");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("E: macro-in-comment %later"),
            "unexpected: {lines:?}"
        );
    }

    #[test]
    fn obsolete_suse_version_check_fires() {
        let results = run_mini("Name: foo\n%if %{?suse_version} < 1314\n%endif\n");
        let lines = lines_for(&results, "obsolete-suse-version-check");
        assert_eq!(lines.len(), 1);
        assert!(lines[0].contains("E: obsolete-suse-version-check 1314"));
    }

    #[test]
    fn obsolete_suse_version_check_fires_for_1320() {
        // 1320 is openSUSE 13.2 only (no SLE product shares the number),
        // so it is obsolete even though it is above the 1315 threshold.
        let results = run_mini("Name: foo\n%if %{?suse_version} == 1320\n%endif\n");
        let lines = lines_for(&results, "obsolete-suse-version-check");
        assert_eq!(lines.len(), 1);
        assert!(lines[0].contains("E: obsolete-suse-version-check 1320"));
    }

    #[test]
    fn invalid_suse_version_check_fires() {
        let results = run_mini("Name: foo\n%if %{?suse_version} > 1700\n%endif\n");
        let lines = lines_for(&results, "invalid-suse-version-check");
        assert_eq!(lines.len(), 1);
        assert!(lines[0].contains("E: invalid-suse-version-check 1700"));
    }

    // Upstream rpmlint#554: NBSP in prose is not a syntax hazard.
    #[test]
    fn nbsp_after_section_keyword_does_not_panic() {
        // The section regexes match a multibyte whitespace
        // separator (NBSP) after the keyword; backing over it by one
        // byte would slice mid-character and panic.
        let spec = "Name: foo\nBuildArch: noarch\n%files\u{a0}\n%{_libdir}/foo\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        // Same shape on a `%package` header: the run must complete
        // and the subpackage header must parse.
        let spec = "Name: foo\nBuildArch: noarch\n%package\u{a0}sub\nSummary: x\n%files -n sub\n%{_libdir}/foo\n";
        let results = run_mini(spec);
        assert_eq!(
            lines_for(&results, "libdir-macro-in-noarch-package").len(),
            1,
            "results: {results:?}"
        );
    }

    #[test]
    fn nbsp_in_description_is_quiet() {
        let results = run_mini("Name: foo\n%description\nhot\u{a0} latte\n");
        assert!(!has(&results, "non-break-space"), "unexpected: {results:?}");
    }

    #[test]
    fn nbsp_in_summary_is_quiet() {
        let results = run_mini("Name: foo\nSummary: hot\u{a0} latte\n");
        assert!(!has(&results, "non-break-space"), "unexpected: {results:?}");
    }

    #[test]
    fn nbsp_in_changelog_is_quiet() {
        let results = run_mini("Name: foo\n%changelog\n* Wed hot\u{a0} latte\n");
        assert!(!has(&results, "non-break-space"), "unexpected: {results:?}");
    }

    #[test]
    fn nbsp_in_scriptlet_still_warns() {
        // The relaxation is prose-only: a NBSP in a code section is still a
        // syntax hazard, so the check must still fire there.
        let results = run_mini("Name: foo\n%prep\nhot\u{a0} latte\n");
        let lines = lines_for(&results, "non-break-space");
        assert_eq!(lines.len(), 1);
        assert!(lines[0].contains("W: non-break-space line 3, char 3"));
    }

    #[test]
    fn nbsp_on_summary_keyword_line_only() {
        // A bare word "Summary" elsewhere is not a tag line.
        let results = run_mini("Name: foo\n%prep\necho Summary\u{a0} here\n");
        assert!(has(&results, "non-break-space"), "missing: {results:?}");
    }

    #[test]
    fn nbsp_summary_prefixed_code_line_still_warns() {
        // A `Summary:`-prefixed line in %prep is code, not a tag line:
        // the prose exemption must not silence it.
        let results = run_mini("Name: foo\n%prep\nSummary: hot\u{a0} latte\n");
        assert!(has(&results, "non-break-space"), "missing: {results:?}");
    }

    #[test]
    fn suse_version_boundaries_are_quiet() {
        // 0, 1315, 1500, 1600 and 1699 hit neither check: 0 means the
        // macro is undefined, 1315 is shared with SLE 12, 1500 with
        // SLE 15, 1600 is SLE 16 / Leap 16, and 1699 is Tumbleweed.
        for v in [0, 1315, 1500, 1600, 1699] {
            let results = run_mini(&format!(
                "Name: foo\n%if %{{?suse_version}} == {v}\n%endif\n"
            ));
            assert!(
                !has(&results, "obsolete-suse-version-check"),
                "{v}: {results:?}"
            );
            assert!(
                !has(&results, "invalid-suse-version-check"),
                "{v}: {results:?}"
            );
        }
    }

    #[test]
    fn suse_version_braced_form_is_checked() {
        // Deliberate improvement over the reference: its `%({\?)?suse_version}?`
        // misses the common `%{suse_version}` form; we match it too.
        let results = run_mini("Name: foo\n%if %{suse_version} < 1000\n%endif\n");
        assert!(has(&results, "obsolete-suse-version-check"), "{results:?}");
    }

    #[test]
    fn sle_version_check_fires() {
        // #1648: the canonical guard spelling, with the `0%{?...}`
        // wrapping, fires with the compared version as detail, and does
        // not trip either suse-version check.
        let results = run_mini("Name: foo\n%if 0%{?sle_version} >= 150000\n%endif\n");
        let lines = lines_for(&results, "sle-version-check");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("W: sle-version-check 150000"));
        assert!(
            !has(&results, "obsolete-suse-version-check")
                && !has(&results, "invalid-suse-version-check"),
            "{results:?}"
        );
    }

    #[test]
    fn sle_version_check_fires_for_sles_spelling() {
        let results = run_mini("Name: foo\n%if 0%{?sles_version} >= 150000\n%endif\n");
        let lines = lines_for(&results, "sle-version-check");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("W: sle-version-check 150000"));
    }

    #[test]
    fn sle_version_check_fires_for_every_macro_spelling() {
        // Bare `%sle_version`, braced `%{sle_version}` and
        // `%{?sle_version}` all count, as do the `sles_version` forms;
        // the check mirrors the suse-version regex, which matches the
        // same three spellings.
        for guard in [
            "%sle_version >= 150000",
            "%{sle_version} >= 150000",
            "%{?sle_version} >= 150000",
            "%sles_version >= 150000",
            "%{sles_version} >= 150000",
            "%{?sles_version} >= 150000",
        ] {
            let spec = format!("Name: foo\n%if {guard}\n%endif\n");
            let results = run_mini(&spec);
            assert!(has(&results, "sle-version-check"), "{guard}: {results:?}");
        }
    }

    #[test]
    fn sle_version_check_fires_for_other_operators() {
        // `<`, `==`, `!=`, `<=` and `>` guards need the audit as much as
        // `>=` ones.
        for guard in [
            "%{?sle_version} < 150000",
            "%{?sle_version} == 150000",
            "%{?sle_version} != 150000",
            "%{?sle_version} <= 150000",
            "%{?sle_version} > 150000",
        ] {
            let spec = format!("Name: foo\n%if {guard}\n%endif\n");
            let results = run_mini(&spec);
            assert!(has(&results, "sle-version-check"), "{guard}: {results:?}");
        }
    }

    #[test]
    fn sle_version_check_stays_quiet() {
        // #1648: other version macros, bare mentions without a
        // comparison, and mentions in comments/prose stay quiet.
        let quiet = [
            // Another version macro entirely.
            "Name: foo\n%if %{?suse_version} >= 150000\n%endif\n",
            // Bare macro, no comparison: presence, not a guard.
            "Name: foo\n%if 0%{?sle_version}\n%endif\n",
            // Comment mention without a comparison.
            "Name: foo\n# sle_version guards need audit\n",
            // A comparison spelled out in %description prose: the
            // package-section check never sees it.
            "Name: foo\n%description\n%if 0%{?sle_version} >= 150000\n",
            // Conditional-with-text form: a default value, not a guard.
            "Name: foo\n%if %{?sle_version:150000}\n%endif\n",
            // A macro as the compared version: no literal version, no guard.
            "Name: foo\n%if %{?sle_version} >= %{sle_version}\n%endif\n",
        ];
        for spec in quiet {
            let results = run_mini(spec);
            assert!(!has(&results, "sle-version-check"), "{spec}: {results:?}");
        }
    }

    #[test]
    fn sle_version_check_stays_quiet_for_commented_comparison() {
        // A commented-out guard is not a guard.
        for spec in [
            "Name: foo\n# %if 0%{?sle_version} >= 150000\n",
            "Name: foo\n  # %if 0%{?sle_version} >= 150000\n",
        ] {
            let results = run_mini(spec);
            assert!(!has(&results, "sle-version-check"), "{spec}: {results:?}");
        }
    }

    #[test]
    fn sle_version_check_stays_quiet_outside_package_section() {
        // The check mirrors the suse-version checks: it only runs on
        // preamble lines, so guards in script sections stay quiet.
        for section in ["%build", "%prep", "%install", "%check"] {
            let spec = format!("Name: foo\n{section}\n%if 0%{{?sle_version}} >= 150000\n");
            let results = run_mini(&spec);
            assert!(
                !has(&results, "sle-version-check"),
                "{section}: {results:?}"
            );
        }
    }

    #[test]
    fn sle_version_check_detail_uses_matched_version() {
        // The detail is the matched version string, not a parse
        // round-trip: leading zeros survive and absurd digit strings do
        // not collapse to `0` on `i64` overflow.
        let results = run_mini("Name: foo\n%if 0%{?sle_version} >= 0150000\n%endif\n");
        let lines = lines_for(&results, "sle-version-check");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("W: sle-version-check 0150000"),
            "{results:?}"
        );
        let huge = "99999999999999999999999999";
        let spec = format!("Name: foo\n%if 0%{{?sle_version}} >= {huge}\n%endif\n");
        let results = run_mini(&spec);
        let lines = lines_for(&results, "sle-version-check");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains(&format!("W: sle-version-check {huge}")),
            "{results:?}"
        );
    }

    #[test]
    fn comparison_operator_skips_parenthesized_versioned_deps() {
        // #362: `(clang >= 17)` and rich expressions using `=<` are boolean
        // dependencies; their operators are legitimate syntax, not misplaced
        // deptoken characters. The reference never warns on these.
        let spec = "Name:           wobble\nVersion:        1.0\nRelease:        1\n\
Summary:        Wobble\nLicense:        MIT\n\
BuildRequires:  (clang >= 17)\n\
BuildRequires:  (cmake(Clang) >= 1.0 with cmake(Clang) =< 2.0)\n\
Requires:       foo<bar\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "comparison-operator-in-deptoken");
        // Only the `foo<bar` positive control fires; the parenthesized
        // boolean dependencies stay silent.
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("foo<bar"), "{results:?}");
        assert!(lines[0].contains("W:"), "{results:?}");
    }

    #[test]
    fn comparison_operator_still_fires_on_glued_operator() {
        // `Requires: foo>=1.0` (no spaces) puts the operator in the deptoken;
        // the reference warns and so do we.
        let results = run_mini(
            "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\nRequires:       foo>=1.0\n",
        );
        let lines = lines_for(&results, "comparison-operator-in-deptoken");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("W:"), "{results:?}");
    }

    #[test]
    fn comparison_operator_silent_on_macro_body_rich_deps() {
        // #588: inside a %define body each line ends with a continuation
        // backslash. Glued to the closing paren (`)\`) it is line
        // punctuation, not part of the token, so rich dependencies stay
        // silent exactly like the spaced spelling.
        for requires in [
            "(tesseract-ocr >= %{version} or libtesseract5 >= %{version})\\",
            "(tesseract-ocr >= %{version} or libtesseract5 >= %{version}) \\",
            "(a >= 1 and b >= 2)\\",
            "(a >= 1 with b < 2)\\",
        ] {
            let spec = format!(
                "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\n\n%description\nWobble.\n\n%define lang_subpkg(m:l:n:o:) \\\n\\\n%package       %{{macrolang}}\\\nSummary:       %{{langname}} language data for %{{name}}\\\nBuildArch:     noarch\\\nRequires:      {requires}\n%lang_subpkg -m eng -n English -o english\n"
            );
            let results = run_mini(&spec);
            let lines = lines_for(&results, "comparison-operator-in-deptoken");
            assert!(lines.is_empty(), "{requires}: {results:?}");
        }
        // Plain preamble spellings of the same rich forms.
        for requires in [
            "(a >= 1 or b >= 2)",
            "(a >= 1 and b >= 2)",
            "(a >= 1 with b < 2)",
        ] {
            let results = run_mini(&format!(
                "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\nRequires:       {requires}\n"
            ));
            let lines = lines_for(&results, "comparison-operator-in-deptoken");
            assert!(lines.is_empty(), "{requires}: {results:?}");
        }
    }

    #[test]
    fn comparison_operator_glued_operator_fires_with_continuation() {
        // Positive control in a %define continuation context: an
        // operator glued into the deptoken itself still warns, with or
        // without the trailing continuation backslash, while the spaced
        // spelling is an ordinary versioned dep and stays silent.
        let spec = "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\n\n%description\nWobble.\n\n%define sub(m:) \\\n\\\n%package       %{macrolang}\\\nSummary:       sub\\\nBuildArch:     noarch\\\nRequires:      foo>=1.0\\\n%sub -m eng\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "comparison-operator-in-deptoken");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("foo>=1.0"), "{results:?}");

        let spaced = "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\n\n%description\nWobble.\n\n%define sub(m:) \\\n\\\n%package       %{macrolang}\\\nSummary:       sub\\\nBuildArch:     noarch\\\nRequires:      foo >= 1.0\\\n%sub -m eng\n";
        let results = run_mini(spaced);
        let lines = lines_for(&results, "comparison-operator-in-deptoken");
        assert!(lines.is_empty(), "{results:?}");
    }

    #[test]
    fn controlchar_in_dep_list_still_fires_without_compop() {
        // Fast path: no comparison operator in the raw line, so `parse_deps`
        // is skipped -- the forbidden-controlchar probe must still fire on
        // the first token.
        let results = run_mini(
            "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\nRequires:       dep\x01x bar\n",
        );
        let lines = lines_for(&results, "forbidden-controlchar-found");
        // The generic line-level check also fires (W:); the dep-list probe
        // is the E: one with the tag detail.
        let tagged: Vec<_> = lines.iter().filter(|l| l.contains(" E: ")).collect();
        assert_eq!(tagged.len(), 1, "{results:?}");
        assert!(tagged[0].contains("Requires: dep\x01x"), "{:?}", tagged[0]);
    }

    #[test]
    fn missing_changelog_section_errors_and_present_stays_quiet() {
        let without = "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\n\n%description\nWobble.\n\n%prep\n%setup -q\n\n%files\n%{_bindir}/*\n";
        let lines = lines_for(&run_mini(without), "no-%changelog-section");
        assert_eq!(lines.len(), 1, "results: {lines:?}");
        assert!(
            lines[0].contains("E: no-%changelog-section"),
            "line: {}",
            lines[0]
        );
        let with = format!(
            "{without}\n%changelog\n* Mon Jan 01 2024 Someone <someone@example.com> - 1.0-1\n- Initial version.\n"
        );
        assert!(
            !has(&run_mini(&with), "no-%changelog-section"),
            "must stay silent"
        );
    }

    #[test]
    fn missing_copyright_comment_warns_and_present_stays_quiet() {
        let base = "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\n\n%description\nWobble.\n\n%prep\n%setup -q\n\n%files\n%{_bindir}/*\n\n%changelog\n* Mon Jan 01 2024 Someone <someone@example.com> - 1.0-1\n- Initial version.\n";
        let lines = lines_for(&run_mini(base), "no-copyright-comment");
        assert_eq!(lines.len(), 1, "results: {lines:?}");
        assert!(
            lines[0].contains("W: no-copyright-comment"),
            "line: {}",
            lines[0]
        );
        // The comment form quiets it.
        let with = format!("# Copyright (c) 2024 Someone\n{base}");
        assert!(
            !has(&run_mini(&with), "no-copyright-comment"),
            "must stay silent"
        );
        // Near misses do not count: the obsolete tag form, prose
        // mentioning copyright, and a longer word sharing the prefix.
        let tag_form = base.replacen(
            "License:        MIT",
            "License:        MIT\nCopyright:      Someone",
            1,
        );
        assert!(has(&run_mini(&tag_form), "no-copyright-comment"));
        let prose = base.replacen("Wobble.\n", "Wobble, copyright by someone.\n", 1);
        assert!(has(&run_mini(&prose), "no-copyright-comment"));
        let longer = format!("# Copyrighted material\n{base}");
        assert!(has(&run_mini(&longer), "no-copyright-comment"));
    }

    #[test]
    fn patch_referenced_but_not_defined_warns() {
        let spec = "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\nSource0:        wobble-1.0.tar.gz\nPatch0:         fix-it.patch\n\n%description\nWobble.\n\n%prep\n%setup -q\n%patch -P 0 -p1\n%patch 1 -p1\n\n%files\n%{_bindir}/*\n\n%changelog\n* Mon Jan 01 2024 Someone <someone@example.com> - 1.0-1\n- Initial version.\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "patch-not-defined");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: patch-not-defined Patch1:"),
            "line: {}",
            lines[0]
        );
        // The defined half stays quiet on both directions.
        assert!(
            lines_for(&results, "patch-not-applied").is_empty(),
            "results: {results:?}"
        );
    }

    #[test]
    fn patch_not_defined_quiet_when_all_referenced_defined() {
        let spec = "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\nSource0:        wobble-1.0.tar.gz\nPatch0:         fix-it.patch\nPatch1:         another.patch\n\n%description\nWobble.\n\n%prep\n%setup -q\n%patch -P 0 -p1\n%patch -P 1 -p1\n\n%files\n%{_bindir}/*\n\n%changelog\n* Mon Jan 01 2024 Someone <someone@example.com> - 1.0-1\n- Initial version.\n";
        let results = run_mini(spec);
        assert!(
            lines_for(&results, "patch-not-defined").is_empty(),
            "results: {results:?}"
        );
    }

    #[test]
    fn bare_patch_defaults_to_patch0_for_not_defined() {
        // A bare `%patch` applies Patch0; with no Patch0 defined it fires.
        let spec = "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\nSource0:        wobble-1.0.tar.gz\n\n%description\nWobble.\n\n%prep\n%setup -q\n%patch -p1\n\n%files\n%{_bindir}/*\n\n%changelog\n* Mon Jan 01 2024 Someone <someone@example.com> - 1.0-1\n- Initial version.\n";
        let lines = lines_for(&run_mini(spec), "patch-not-defined");
        assert_eq!(lines.len(), 1, "lines: {lines:?}");
        assert!(
            lines[0].contains("W: patch-not-defined Patch0:"),
            "line: {}",
            lines[0]
        );
    }

    /// (level, line number) of every finding for `check`, from the
    /// structured findings: the rendered line carries neither.
    fn findings_for(text: &str, check: &str) -> Vec<(Level, Option<u32>)> {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.spec");
        std::fs::write(&path, text).unwrap();
        let pkg = SpecPkg::open(&path).unwrap();
        let config = config_mini();
        let mut spec_check = SpecCheck::new(&config);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        spec_check.check_spec(&pkg, &config, &mut out);
        out.findings()
            .iter()
            .filter(|f| f.check == check)
            .map(|f| (f.level, f.line))
            .collect()
    }

    /// A minimal spec carrying `patch` (a `Patch:` line, plus any
    /// `%define`s or comment lines above it) after the `Source0:` line.
    fn patch_spec(patch: &str) -> String {
        let mut spec = String::from(
            "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\nSource0:        wobble-1.0.tar.gz\n",
        );
        spec.push_str(patch);
        spec.push_str("\n\n%description\nWobble.\n\n%prep\n%setup -q\n\n%files\n%{_bindir}/*\n\n%changelog\n* Mon Jan 01 2024 Someone <someone@example.com> - 1.0-1\n- Initial version.\n");
        spec
    }

    #[test]
    fn patch_version_macro_spellings() {
        // Every spelling rpm expands to the version (verified with
        // `rpm --eval`): braced, unbraced, conditional, and through a
        // `%define`.
        let cases: &[&str] = &[
            "Patch0: fix-%{version}.patch",
            "Patch0: fix-%version.patch",
            "Patch0: fix-%{?version}.patch",
            "Patch0: fix-%{version:-1.0}.patch",
            // `:+` / `:?` are no alternate-expansion form in rpm:
            // `%{NAME:ARGUMENT}` passes the string as the sole
            // argument, which a non-parametric macro ignores, so the
            // macro still expands to the version (rpm-macros(7);
            // verified with `rpm --eval` on 4.20.1 and 6.1.0).
            "Patch0: fix-%{version:+1.0}.patch",
            "Patch0: fix-%{version:?x}.patch",
            "Patch0: fix-%{version:bar}.patch",
            "Patch0: fix-%{?version:%{version}}.patch",
            // A bare `!` is dropped, so `%{!version}` is the value.
            "Patch0: fix-%{!version}.patch",
            "Patch0: fix-%{!version:bar}.patch",
            "%define myver %{version}\nPatch0: fix-%{myver}.patch",
            "%define myver 9\nPatch0: fix-%{?myver:%{version}}.patch",
            // `%{myver:-%{version}}` expands the inner `%{version}` to
            // the version number, so the name still changes on a bump.
            "Patch0: fix-%{myver:-%{version}}.patch",
            // A conditional on an unknown macro is fail-closed: the
            // branch may be live in the build environment.
            "Patch0: fix-%{!?myver:%{version}}.patch",
            "Patch0: fix-%{?myver:%{version}}.patch",
            "%global myver %{version}\nPatch0: fix-%{myver}.patch",
            // A six-deep `%define` chain still resolves (ten passes).
            "%define a1 %{a2}\n%define a2 %{a3}\n%define a3 %{a4}\n%define a4 %{a5}\n%define a5 %{a6}\n%define a6 %{version}\nPatch0: fix-%{a1}.patch",
            // The version in a directory component renames the path.
            "Patch0: %{version}/fix.patch",
            // A macro-built URL is still a URL, so the version in its
            // path stays quiet -- but a version in the base name fires.
            "%define dl https://example.com\nPatch0: %{dl}/fix-%{version}.patch",
            // A nested URL in the query does not make the value a URL:
            // the version in the outer path renames the file.
            "Patch0: https:example.com/?next=https://other.org/v%{version}/fix.patch",
            // A defined-but-unexpandable macro still resolves the
            // conditional tests: `%{?flag:...}` is live.
            "%define flag a b\nPatch0: fix-%{?flag:%{version}}.patch",
        ];
        for case in cases {
            let lines = lines_for(&run_mini(&patch_spec(case)), "patch-version-macro");
            assert_eq!(lines.len(), 1, "case {case}: lines: {lines:?}");
            assert!(
                lines[0].contains("E: patch-version-macro Patch0:"),
                "case {case}: line: {}",
                lines[0]
            );
        }
    }

    #[test]
    fn patch_version_macro_literal_spellings_are_quiet() {
        // Spellings rpm leaves literal, or that expand away from the
        // version (verified with `rpm --eval`): a different macro name,
        // an escaped `%%`, a branch that expands to its own text, and a
        // dead `!?version` branch.
        let cases: &[&str] = &[
            "Patch0: fix-%{version-foo}.patch",
            "Patch0: fix-%{version.1}.patch",
            "Patch0: fix-%{versioned}.patch",
            "Patch0: fix-%%{version}.patch",
            "Patch0: fix-%{?version:bar}.patch",
            "Patch0: fix-%{!?version:%{version}}.patch",
            // `%{!?version}` is empty: `version` is always defined.
            "Patch0: fix-%{!?version}.patch",
            // `%{!?myver:...}` with `myver` defined: the branch is dead.
            "%define myver 9
Patch0: fix-%{!?myver:%{version}}.patch",
            "%define myver %{version}
Patch0: fix-%{!?myver}.patch",
            // A `%define` below the `Patch:` line is invisible to it.
            "Patch0: fix-%{myver}.patch
%define myver %{version}",
            // A version in a URL's path or host does not rename the
            // downloaded file.
            "Patch0: https://github.com/foo/bar/releases/download/v%{version}/fix.patch",
            "Patch0: https://%{version}.example.com/fix.patch",
            // A macro-built URL: the version sits in the URL's path.
            "%define dl https://example.com\nPatch0: %{dl}/v%{version}/fix.patch",
            // `%{myver:+...}` / `%{myver:?...}` expand to `myver`'s
            // value, not the branch (see the `:+` note above): the
            // version hidden in the branch is an ignored argument.
            "%define myver 9\nPatch0: fix-%{myver:+%{version}}.patch",
            "%define myver 9\nPatch0: fix-%{myver:?%{version}}.patch",
            // A multi-token `%define` is still a plain macro, so the
            // `%{name:...}` suffix is an ignored argument even though
            // the value cannot be inlined: a `%{version}` hidden in
            // the suffix must not make the file read as versioned
            // (#1647 Low 5).
            "%define flag a b\nPatch0: fix-%{flag:%{version}}.patch",
            "%define flag a b\nPatch0: fix-%{flag:+%{version}}.patch",
            "%define dl_urls https://example.com/a https://example.com/b\nPatch0: fix-%{dl_urls:%{version}}.patch",
            // An empty or multi-token `%define` is still defined, so a
            // `%{!?flag:...}` branch is dead even though the value
            // cannot be inlined.
            "%define flag\nPatch0: fix-%{!?flag:%{version}}.patch",
            "%define flag a b\nPatch0: fix-%{!?flag:%{version}}.patch",
            "Patch0: fix-1.0.patch",
        ];
        for case in cases {
            let results = run_mini(&patch_spec(case));
            assert!(
                !has(&results, "patch-version-macro"),
                "case {case}: {:?}",
                lines_for(&results, "patch-version-macro")
            );
        }
    }

    #[test]
    fn patch_version_macro_ignores_sources() {
        // `%{version}` in a source URL is the standard convention.
        let spec = "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\nSource0:        https://example.com/wobble-%{version}.tar.gz\nPatch0:         fix-1.0.patch\n\n%description\nWobble.\n\n%prep\n%setup -q\n\n%files\n%{_bindir}/*\n\n%changelog\n* Mon Jan 01 2024 Someone <someone@example.com> - 1.0-1\n- Initial version.\n";
        let results = run_mini(spec);
        assert!(
            !has(&results, "patch-version-macro"),
            "{:?}",
            lines_for(&results, "patch-version-macro")
        );
    }

    #[test]
    fn patch_version_macro_reports_the_patch_line_as_an_error() {
        // The `Patch:` line is line 7 of the spec below.
        let findings = findings_for(
            &patch_spec("Patch0: fix-%{version}.patch"),
            "patch-version-macro",
        );
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(findings[0], (Level::Error, Some(7)));
    }

    #[test]
    fn patch_tag_missing() {
        let cases: &[(&str, &str)] = &[
            // No comment above the line at all.
            ("Patch0: fix-it.patch", "has no PATCH-* tag"),
            // A longer category is not the tag it starts with.
            (
                "# PATCH-FIX-UPSTREAM-FOO: fix-it.patch https://example.com/x\nPatch0: fix-it.patch",
                "has no PATCH-* tag",
            ),
            // The tag names a different file.
            (
                "# PATCH-FIX-UPSTREAM: other.patch https://github.com/foo/bar/pull/1\nPatch0: fix-it.patch",
                "does not name it",
            ),
            // The tag names a shorter file than the patch.
            (
                "# PATCH-FIX-UPSTREAM: fix-it.patch https://github.com/foo/bar/pull/1\nPatch0: fix-it-1.2.3.patch",
                "does not name it",
            ),
            // An UPSTREAM tag with no reference.
            (
                "# PATCH-FIX-UPSTREAM: fix-it.patch\nPatch0: fix-it.patch",
                "cites no reference",
            ),
            // `XPATCH-...` is not a tag: the token is longer.
            (
                "# XPATCH-FIX-UPSTREAM: fix-it.patch https://example.com/x\nPatch0: fix-it.patch",
                "has no PATCH-* tag",
            ),
            // A hyphenated prefix is not a tag either: the tag is the
            // tail of a longer hyphenated token.
            (
                "# FOO-PATCH-FIX-UPSTREAM: fix-it.patch https://example.com/x\nPatch0: fix-it.patch",
                "has no PATCH-* tag",
            ),
        ];
        for (patch, message) in cases {
            let lines = lines_for(&run_mini(&patch_spec(patch)), "patch-tag");
            assert_eq!(lines.len(), 1, "patch {patch}: lines: {lines:?}");
            assert!(
                lines[0].contains(message),
                "patch {patch}: line: {}",
                lines[0]
            );
        }
    }

    #[test]
    fn patch_tag_quiet() {
        // A tag naming the file, with a reference where one is due, is
        // quiet -- and so are the tags that need no reference.
        let cases: &[&str] = &[
            "# PATCH-FIX-UPSTREAM: fix-it.patch https://github.com/foo/bar/pull/1\nPatch0: fix-it.patch",
            "# PATCH-FIX-UPSTREAM: fix-it.patch bsc#1234567\nPatch0: fix-it.patch",
            "# PATCH-FIX-UPSTREAM: fix-it.patch abcdef1234567890abcdef1234567890abcdef12\nPatch0: fix-it.patch",
            "# PATCH-FIX-OPENSUSE: fix-it.patch\nPatch0: fix-it.patch",
            "# PATCH-FEATURE-SLE: fix-it.patch\nPatch0: fix-it.patch",
            "# PATCH-NEEDS-REBASE: fix-it.patch\nPatch0: fix-it.patch",
            // A URL patch value is matched by its base name.
            "# PATCH-FIX-UPSTREAM: fix-it.patch https://github.com/foo/bar/pull/1\nPatch0: https://example.com/fix-it.patch",
            // A tag may name the file with the concrete version, not
            // the macro (`fix-1.0.patch` for `fix-%{version}.patch`),
            // or with the macro itself.
            "# PATCH-FIX-UPSTREAM: fix-1.0.patch https://github.com/foo/bar/pull/1\nPatch0: fix-%{version}.patch",
            "# PATCH-FIX-UPSTREAM: fix-%{version}.patch https://github.com/foo/bar/pull/1\nPatch0: fix-%{version}.patch",
            // A conditional around the `Patch:` line does not end the
            // comment block.
            "%if 0%{?suse_version}\n# PATCH-FIX-UPSTREAM: fix-it.patch https://github.com/foo/bar/pull/1\n%endif\nPatch0: fix-it.patch",
        ];
        for case in cases {
            let results = run_mini(&patch_spec(case));
            assert!(
                !has(&results, "patch-tag"),
                "case {case}: {:?}",
                lines_for(&results, "patch-tag")
            );
        }
    }

    #[test]
    fn patch_tag_reference_may_sit_anywhere_in_the_block() {
        // The reference may sit on a line below or above the tag, or be
        // cited by another naming tag: the whole comment block counts.
        let cases: &[&str] = &[
            "# PATCH-FIX-UPSTREAM: fix-it.patch\n# See https://github.com/foo/bar/pull/1\nPatch0: fix-it.patch",
            "# See https://github.com/foo/bar/pull/1\n# PATCH-FIX-UPSTREAM: fix-it.patch\nPatch0: fix-it.patch",
            "# PATCH-FIX-OPENSUSE: fix-it.patch https://github.com/foo/bar/pull/1\n# PATCH-FIX-UPSTREAM: fix-it.patch\nPatch0: fix-it.patch",
            "# PATCH-FIX-UPSTREAM: fix-it.patch github.com/foo/bar/pull/1\nPatch0: fix-it.patch",
            "# PATCH-FIX-UPSTREAM: fix-it.patch ABCDEF1234567890ABCDEF1234567890ABCDEF12\nPatch0: fix-it.patch",
            "# PATCH-FIX-UPSTREAM: fix-it.patch https://github.com/foo/bar/pull/1\n\nPatch0: fix-it.patch",
            // A 64-char SHA-256 hash counts.
            "# PATCH-FIX-UPSTREAM: fix-it.patch 9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08\nPatch0: fix-it.patch",
            // Two tags for different files on one line: only the
            // OPENSUSE tag names this file, so no reference is due.
            "# PATCH-FIX-UPSTREAM: other.patch PATCH-FIX-OPENSUSE: fix-it.patch\nPatch0: fix-it.patch",
            // A forge path segment named like the patch file.
            "# PATCH-FIX-UPSTREAM: fix-it.patch gh#foo/fix-it.patch#1\nPatch0: fix-it.patch",
            // The `www.` / `gist.` subdomains of a forge host count.
            "# PATCH-FIX-UPSTREAM: fix-it.patch www.github.com/foo/bar/pull/1\nPatch0: fix-it.patch",
            "# PATCH-FIX-UPSTREAM: fix-it.patch gist.github.com/foo/abcdef1234567890\nPatch0: fix-it.patch",
            // An underscore tracker word.
            "# PATCH-FIX-UPSTREAM: fix-it.patch my_tracker#123\nPatch0: fix-it.patch",
            // A hyphenated tracker word counts as a bug id too.
            "# PATCH-FIX-UPSTREAM: fix-it.patch my-tracker#123\nPatch0: fix-it.patch",
            // The discriminating hyphen pin: `foo-2bar#123` only matches
            // with `-` in the word scan (the scan restarts at `tracker`
            // in `my-tracker#123`, so that pin passes either way).
            "# PATCH-FIX-UPSTREAM: fix-it.patch foo-2bar#123\nPatch0: fix-it.patch",
            // A `%define` between the tag and the `Patch:` line.
            "# PATCH-FIX-UPSTREAM: fix-it.patch https://github.com/foo/bar/pull/1\n%define myver 1.0\nPatch0: fix-it.patch",
            // A `%undefine` between the tag and the `Patch:` line.
            "# PATCH-FIX-UPSTREAM: fix-it.patch https://github.com/foo/bar/pull/1\n%undefine myver\nPatch0: fix-it.patch",
        ];
        for case in cases {
            let results = run_mini(&patch_spec(case));
            assert!(
                !has(&results, "patch-tag"),
                "case {case}: {:?}",
                lines_for(&results, "patch-tag")
            );
        }
    }

    #[test]
    fn patch_tag_every_naming_upstream_tag_needs_a_reference() {
        let cases: &[(&str, &str)] = &[
            // A bare UPSTREAM tag is not excused by a later OPENSUSE tag.
            (
                "# PATCH-FIX-UPSTREAM: fix-it.patch\n# PATCH-FIX-OPENSUSE: fix-it.patch\nPatch0: fix-it.patch",
                "cites no reference",
            ),
            // The patch file's own download URL is not a reference.
            (
                "# PATCH-FIX-UPSTREAM: fix-it.patch\nPatch0: https://example.com/fix-it.patch",
                "cites no reference",
            ),
            // Two tags on one line: the UPSTREAM one still needs one.
            (
                "# PATCH-FIX-OPENSUSE: fix-it.patch PATCH-FIX-UPSTREAM: fix-it.patch\nPatch0: fix-it.patch",
                "cites no reference",
            ),
            // A forge host as a path segment is no reference.
            (
                "# PATCH-FIX-UPSTREAM: fix-it.patch foo/github.com/bar\nPatch0: fix-it.patch",
                "cites no reference",
            ),
            // A subdomain of a forge host is no reference either.
            (
                "# PATCH-FIX-UPSTREAM: fix-it.patch foo.github.com/bar\nPatch0: fix-it.patch",
                "cites no reference",
            ),
        ];
        for (patch, message) in cases {
            let lines = lines_for(&run_mini(&patch_spec(patch)), "patch-tag");
            assert_eq!(lines.len(), 1, "patch {patch}: lines: {lines:?}");
            assert!(
                lines[0].contains(message),
                "patch {patch}: line: {}",
                lines[0]
            );
        }
    }

    #[test]
    fn patch_tag_layout_rules_are_pinned() {
        // The tag lives on the comment lines directly above the `Patch:`
        // line, naming the file on its own line: a tag on the `Patch:`
        // line itself, or a tag split from its file, does not count.
        let cases: &[(&str, &str)] = &[
            (
                "Patch0: fix-it.patch # PATCH-FIX-UPSTREAM: fix-it.patch https://github.com/foo/bar/pull/1",
                "has no PATCH-* tag",
            ),
            (
                "# PATCH-FIX-UPSTREAM:\n# fix-it.patch https://github.com/foo/bar/pull/1\nPatch0: fix-it.patch",
                "does not name it",
            ),
        ];
        for (patch, message) in cases {
            let lines = lines_for(&run_mini(&patch_spec(patch)), "patch-tag");
            assert_eq!(lines.len(), 1, "patch {patch}: lines: {lines:?}");
            assert!(
                lines[0].contains(message),
                "patch {patch}: line: {}",
                lines[0]
            );
        }
    }

    #[test]
    fn patch_version_macro_deep_nesting_does_not_overflow() {
        // Forty nested conditionals: the expander caps its recursion
        // and leaves the value as written, the iterative matcher still
        // finds the version inside.
        let nested = format!("{}{}{}", "%{?a:".repeat(40), "%{version}", "}".repeat(40));
        let spec = patch_spec(&format!("Patch0: fix-{nested}.patch"));
        let lines = lines_for(&run_mini(&spec), "patch-version-macro");
        assert_eq!(lines.len(), 1, "lines: {lines:?}");
    }

    #[test]
    fn patch_version_macro_bare_patch_renders_as_patch() {
        let lines = lines_for(
            &run_mini(&patch_spec("Patch: fix-%{version}.patch")),
            "patch-version-macro",
        );
        assert_eq!(lines.len(), 1, "lines: {lines:?}");
        assert!(
            lines[0].contains("E: patch-version-macro Patch: fix-%{version}.patch"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn patch_version_macro_in_package_section() {
        // A `Patch:` line in a `%package` section is checked too.
        let spec = "Name:           wobble\nVersion:        1.0\nRelease:        1\nSummary:        Wobble\nLicense:        MIT\nSource0:        wobble-1.0.tar.gz\n\n%description\nWobble.\n\n%package foo\nSummary:        Foo\nPatch0:         fix-%{version}.patch\n\n%description foo\nFoo.\n\n%prep\n%setup -q\n\n%files\n%{_bindir}/*\n\n%changelog\n* Mon Jan 01 2024 Someone <someone@example.com> - 1.0-1\n- Initial version.\n";
        let lines = lines_for(&run_mini(spec), "patch-version-macro");
        assert_eq!(lines.len(), 1, "lines: {lines:?}");
        assert!(
            lines[0].contains("E: patch-version-macro Patch0:"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn patch_tag_reports_a_warning_on_the_patch_line() {
        let findings = findings_for(&patch_spec("Patch0: fix-it.patch"), "patch-tag");
        assert_eq!(findings.len(), 1, "findings: {findings:?}");
        assert_eq!(findings[0], (Level::Warning, Some(7)));
    }

    #[test]
    fn fixture_exercising_major_checks() {
        let config = config_mini();
        let spec = r#"Name:           wobble
Version:        1.0
Release:        1
Summary:        Wobble
License:        MIT
Group:          Not/A/Group
Source0:        wobble-1.0.tar.gz
Patch0:         fix-it.patch
Patch1:         another.patch
BuildArch:      x86_64
BuildRoot:      /var/tmp/wobble
Packager:       somebody
Prefix:         /opt/wobble
Requires:       foo<bar
Provides:       wobble-cap
BuildRequires:  update-desktop-files

%description
Wobble.

%prep
%setup -q
%patch -P 0 -p1

%build
./configure
make

%install
make install

%files
%{_bindir}/*

%changelog
"#;
        let results = run_with(spec, &config);
        for check in [
            "buildarch-instead-of-exclusivearch-tag",
            "hardcoded-packager-tag",
            "comparison-operator-in-deptoken",
            "suse-update-desktop-file-deprecated",
            "no-%check-section",
            "shared-dir-glob-in-files",
            "patch-not-applied",
        ] {
            assert!(has(&results, check), "missing {check}: {results:?}");
        }
        // Negative pin for the removed `configure-without-libdir-spec`
        // finding: the bare `./configure` above stays silent.
        assert!(
            !has(&results, "configure-without-libdir-spec"),
            "must stay silent: {results:?}"
        );
        // Patch0 applied via `%patch -P 0`; Patch1 never applied.
        let not_applied = lines_for(&results, "patch-not-applied");
        assert_eq!(not_applied.len(), 1);
        assert!(
            not_applied[0].contains("Patch1:"),
            "line: {}",
            not_applied[0]
        );
    }

    #[test]
    fn hardcoded_identity_tags_fire_in_preamble() {
        let spec = "Name: foo\nVendor: Acme\nPackager: somebody\nDistribution: Acme Linux\n%description\nx\n%changelog\n";
        let results = run_mini(spec);
        for check in [
            "hardcoded-vendor-tag",
            "hardcoded-packager-tag",
            "hardcoded-distribution-tag",
        ] {
            let lines = lines_for(&results, check);
            assert_eq!(lines.len(), 1, "{check}: {results:?}");
            assert!(lines[0].contains(&format!("E: {check}")), "{}", lines[0]);
        }
    }

    #[test]
    fn hardcoded_identity_tags_fire_indented_and_in_subpackage() {
        let spec = "Name: foo\n  Vendor: Acme\n Packager: somebody\n%description\nx\n%package bar\nSummary: Bar\n\tDistribution: Acme Linux\n%description bar\ny\n%changelog\n";
        let results = run_mini(spec);
        assert_eq!(
            lines_for(&results, "hardcoded-vendor-tag").len(),
            1,
            "{results:?}"
        );
        assert_eq!(
            lines_for(&results, "hardcoded-packager-tag").len(),
            1,
            "{results:?}"
        );
        assert_eq!(
            lines_for(&results, "hardcoded-distribution-tag").len(),
            1,
            "{results:?}"
        );
    }

    #[test]
    fn hardcoded_identity_tags_quiet_empty_macro_and_prose() {
        let spec = "Name: foo\nVendor: %{vendor}\nPackager:\nDistribution:\nVendor:\nPackager: %{packager}\nDistribution: %distribution\n%description\nVendor: Acme\n%changelog\n* Mon Jan 01 2024 Someone <s@example.com> - 1-1\n- Vendor: Acme\n";
        let results = run_mini(spec);
        for check in [
            "hardcoded-vendor-tag",
            "hardcoded-packager-tag",
            "hardcoded-distribution-tag",
        ] {
            assert!(!has(&results, check), "{check}: {results:?}");
        }
    }

    #[test]
    fn hardcoded_identity_tags_suse_flavor_errors_generic_preserves_packager_warning() {
        // Same spec under both configurations: the SUSE flavors
        // error on all three identity tags; the generic flavor preserves
        // the pre-existing behaviour (no Vendor/Distribution finding,
        // Packager at Warning, indented Packager quiet, macro-valued
        // Packager still fires).
        let spec = "Name: foo\nVendor: Acme\nPackager: somebody\nDistribution: Acme Linux\n%description\nx\n%changelog\n";
        for flavor in ["opensuse", "slfo"] {
            let config = Config {
                mini_mode: true,
                flavor: flavor.to_string(),
                ..Config::default()
            };
            let results = run_with(spec, &config);
            for check in [
                "hardcoded-vendor-tag",
                "hardcoded-packager-tag",
                "hardcoded-distribution-tag",
            ] {
                let lines = lines_for(&results, check);
                assert_eq!(lines.len(), 1, "{flavor} {check}: {results:?}");
                assert!(lines[0].contains(&format!("E: {check}")), "{}", lines[0]);
            }
        }
        let generic = Config {
            mini_mode: true,
            flavor: "generic".to_string(),
            ..Config::default()
        };
        let results = run_with(spec, &generic);
        assert!(!has(&results, "hardcoded-vendor-tag"), "{results:?}");
        assert!(!has(&results, "hardcoded-distribution-tag"), "{results:?}");
        let lines = lines_for(&results, "hardcoded-packager-tag");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("W: hardcoded-packager-tag"),
            "{}",
            lines[0]
        );
        let legacy =
            "Name: foo\n Packager: somebody\nPackager: %{packager}\n%description\nx\n%changelog\n";
        let results = run_with(legacy, &generic);
        let lines = lines_for(&results, "hardcoded-packager-tag");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(
            lines[0].contains("W: hardcoded-packager-tag"),
            "{}",
            lines[0]
        );
    }

    #[test]
    fn update_desktop_files_in_requires_post_fires_1662() {
        let results = run_mini(
            "Name: foo\nRequires(post): update-desktop-files\n%description\nx\n%changelog\n",
        );
        let found = lines_for(&results, "update-desktop-files-in-requires-post");
        assert_eq!(found.len(), 1, "{results:?}");
    }

    #[test]
    fn update_desktop_files_in_requires_post_list_and_qualifiers_1662() {
        // A list value still fires, as does a multi-qualifier form.
        let results = run_mini(
            "Name: foo\nRequires(post): foo, update-desktop-files\n%description\nx\n%changelog\n",
        );
        assert!(
            has(&results, "update-desktop-files-in-requires-post"),
            "{results:?}"
        );
        let results = run_mini(
            "Name: foo\nRequires(post,pre): update-desktop-files\n%description\nx\n%changelog\n",
        );
        assert!(
            has(&results, "update-desktop-files-in-requires-post"),
            "{results:?}"
        );
    }

    #[test]
    fn update_desktop_files_in_requires_post_rich_dep_1662() {
        // A parenthesized rich dependency still names the tool:
        // `parse_deps` keeps `(...)` whole as one token, so the plain
        // name comparison misses it.
        for spec in [
            "Name: foo\nRequires(post): (update-desktop-files or foo)\n%description\nx\n%changelog\n",
            "Name: foo\nRequires(post): (foo and update-desktop-files)\n%description\nx\n%changelog\n",
            "Name: foo\nRequires(post): (update-desktop-files)\n%description\nx\n%changelog\n",
        ] {
            let results = run_mini(spec);
            assert!(
                has(&results, "update-desktop-files-in-requires-post"),
                "must fire for {spec:?}: {results:?}"
            );
        }
        // A rich expression naming anything else stays quiet.
        let results = run_mini(
            "Name: foo\nRequires(post): (something-else or foo)\n%description\nx\n%changelog\n",
        );
        assert!(
            !has(&results, "update-desktop-files-in-requires-post"),
            "{results:?}"
        );
    }

    #[test]
    fn update_desktop_files_in_requires_post_quiet_cases_1662() {
        // Plain Requires:, Requires(pre):, another Requires(post):
        // value, a commented-out line and a name mentioned only in
        // an inline comment all stay quiet.
        for spec in [
            "Name: foo\nRequires: update-desktop-files\n%description\nx\n%changelog\n",
            "Name: foo\nRequires(pre): update-desktop-files\n%description\nx\n%changelog\n",
            "Name: foo\nRequires(post): something-else\n%description\nx\n%changelog\n",
            "Name: foo\n# Requires(post): update-desktop-files\n%description\nx\n%changelog\n",
            "Name: foo\nRequires(post): foo # update-desktop-files\n%description\nx\n%changelog\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "update-desktop-files-in-requires-post"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn update_desktop_files_in_requires_post_subpackage_1662() {
        let results = run_mini(
            "Name: foo\n%package sub\nSummary: x\nRequires(post): update-desktop-files\n%description\nx\n%description -n sub\nx\n%changelog\n",
        );
        assert!(
            has(&results, "update-desktop-files-in-requires-post"),
            "{results:?}"
        );
    }

    #[test]
    fn python_pytest_without_pytest_arch_fires_1657() {
        let results = run_mini("Name: foo\n%description\nx\n%check\n%pytest\n%changelog\n");
        let found = lines_for(&results, "python-pytest-without-pytest-arch");
        assert_eq!(found.len(), 1, "{results:?}");
        assert!(found[0].contains("%pytest"), "line: {}", found[0]);
    }

    #[test]
    fn python_pytest_without_pytest_arch_with_args_fires_1657() {
        let results =
            run_mini("Name: foo\n%description\nx\n%check\n%pytest -k 'not network'\n%changelog\n");
        assert!(
            has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
    }

    #[test]
    fn python_pytest_without_pytest_arch_quiet_cases_1657() {
        // Noarch packages correctly use plain %pytest; an archful
        // package using %pytest_arch stays quiet, as do a commented-out
        // %pytest, the bare pytest binary, and a %check section with
        // no pytest invocation at all.
        for spec in [
            "Name: foo\nBuildArch: noarch\n%description\nx\n%check\n%pytest\n%changelog\n",
            "Name: foo\n%description\nx\n%check\n%pytest_arch\n%changelog\n",
            "Name: foo\n%description\nx\n%check\n# %pytest\n%changelog\n",
            "Name: foo\n%description\nx\n%check\npytest\n%changelog\n",
            "Name: foo\n%description\nx\n%check\nmake test\n%changelog\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "python-pytest-without-pytest-arch"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn python_pytest_without_pytest_arch_arch_variant_suppresses_1657() {
        // A %check section that runs both stays quiet: the arch
        // variant is present, so the plain invocation is not a
        // missing-%pytest_arch case.
        let results = run_mini(
            "Name: foo\n%description\nx\n%check\n%pytest_arch\n%pytest -k slow\n%changelog\n",
        );
        assert!(
            !has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
    }

    #[test]
    fn python_pytest_without_pytest_arch_brace_forms_1657() {
        // The braced macro forms behave like the bare ones.
        let results = run_mini("Name: foo\n%description\nx\n%check\n%{pytest}\n%changelog\n");
        assert!(
            has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
        let results = run_mini("Name: foo\n%description\nx\n%check\n%{pytest_arch}\n%changelog\n");
        assert!(
            !has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
        // An escaped `%%pytest` is literal text, not a run.
        let results = run_mini("Name: foo\n%description\nx\n%check\n%%pytest\n%changelog\n");
        assert!(
            !has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
    }

    #[test]
    fn python_pytest_without_pytest_arch_conditional_noarch_1657() {
        // A noarch declaration in one branch of a condition and a
        // plain %pytest in the other branch still fire: the package
        // is archful where the invocation runs.
        let results = run_mini(
            "Name: foo\n%if 0%{?with_flavour}\nBuildArch: noarch\n%endif\n%description\nx\n%check\n%if 0%{?with_flavour}\n%pytest\n%else\n%pytest\n%endif\n%changelog\n",
        );
        let found = lines_for(&results, "python-pytest-without-pytest-arch");
        assert_eq!(found.len(), 1, "{results:?}");
        // The same declaration outside any condition quiets a
        // conditional invocation.
        let results = run_mini(
            "Name: foo\nBuildArch: noarch\n%description\nx\n%check\n%if 0%{?with_tests}\n%pytest\n%endif\n%changelog\n",
        );
        assert!(
            !has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
    }

    #[test]
    fn python_pytest_without_pytest_arch_exclusive_arch_branch_fires_1657() {
        // A %pytest_arch in one branch of a condition does not quiet
        // a plain %pytest in the other branch: the %else arm runs
        // plain %pytest with no arch variant.
        let results = run_mini(
            "Name: foo\n%description\nx\n%check\n%if 0%{?with_flavour}\n%pytest_arch\n%else\n%pytest\n%endif\n%changelog\n",
        );
        let found = lines_for(&results, "python-pytest-without-pytest-arch");
        assert_eq!(found.len(), 1, "{results:?}");
        // The same branch does quiet it: the arch variant can run in
        // the same build as the plain invocation.
        let results = run_mini(
            "Name: foo\n%description\nx\n%check\n%if 0%{?with_flavour}\n%pytest_arch\n%pytest\n%endif\n%changelog\n",
        );
        assert!(
            !has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
    }

    #[test]
    fn python_pytest_without_pytest_arch_nested_depth_arch_does_not_cover_1657() {
        // A %pytest_arch under one condition at depth 0 does not cover
        // a plain %pytest under a different condition with the same
        // condition nested deeper: the plain runs where bar holds and
        // foo does not, and no arch invocation can run there.
        let results = run_mini(
            "Name: foo\n%description\nx\n%check\n%if 0%{?with_foo}\n%pytest_arch\n%endif\n%if 0%{?with_bar}\n%if 0%{?with_foo}\n%else\n%pytest\n%endif\n%endif\n%changelog\n",
        );
        let found = lines_for(&results, "python-pytest-without-pytest-arch");
        assert_eq!(found.len(), 1, "{results:?}");
    }

    #[test]
    fn python_pytest_without_pytest_arch_conditional_arch_must_cover_1657() {
        // A %pytest_arch under one condition does not quiet an
        // unconditional plain %pytest: the condition-false build runs
        // plain with no arch variant. Arch variants in both branches
        // of one condition jointly cover it: every build runs one.
        let results = run_mini(
            "Name: foo\n%description\nx\n%check\n%if 0%{?with_foo}\n%pytest_arch\n%endif\n%pytest\n%changelog\n",
        );
        let found = lines_for(&results, "python-pytest-without-pytest-arch");
        assert_eq!(found.len(), 1, "{results:?}");
        let results = run_mini(
            "Name: foo\n%description\nx\n%check\n%if 0%{?with_foo}\n%pytest_arch\n%else\n%pytest_arch\n%endif\n%pytest\n%changelog\n",
        );
        assert!(
            !has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
    }

    #[test]
    fn python_pytest_without_pytest_arch_conditional_noarch_must_cover_1657() {
        // A noarch declaration under one condition does not quiet an
        // unconditional invocation: the cond=false build is archful
        // and runs plain %pytest. Neither does a declaration under a
        // different condition than the invocation.
        for spec in [
            "Name: foo\n%if 0%{?with_flavour}\nBuildArch: noarch\n%endif\n%description\nx\n%check\n%pytest\n%changelog\n",
            "Name: foo\n%if 0%{?with_flavour}\nBuildArch: noarch\n%endif\n%description\nx\n%check\n%if 0%{?with_tests}\n%pytest\n%endif\n%changelog\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "python-pytest-without-pytest-arch");
            assert_eq!(found.len(), 1, "must fire for {spec:?}: {results:?}");
        }
        // Declarations in both branches of one condition jointly
        // cover an unconditional invocation: every build is noarch.
        let results = run_mini(
            "Name: foo\n%if 0%{?with_flavour}\nBuildArch: noarch\n%else\nBuildArch: noarch\n%endif\n%description\nx\n%check\n%pytest\n%changelog\n",
        );
        assert!(
            !has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
    }

    #[test]
    fn python_pytest_without_pytest_arch_backticked_forms_1657() {
        // A backticked `%pytest` is still a run: the backtick is a
        // command-position separator, like `;` or `(`.
        for spec in [
            "Name: foo\n%description\nx\n%check\n`%pytest`\n%changelog\n",
            "Name: foo\n%description\nx\n%check\n`%{pytest}`\n%changelog\n",
            "Name: foo\n%description\nx\n%check\nout=`%pytest -k slow`\n%changelog\n",
        ] {
            let results = run_mini(spec);
            assert!(
                has(&results, "python-pytest-without-pytest-arch"),
                "must fire for {spec:?}: {results:?}"
            );
        }
        // And a backticked `%pytest_arch` still counts as the covering
        // variant.
        for spec in [
            "Name: foo\n%description\nx\n%check\n`%pytest_arch`\n%changelog\n",
            "Name: foo\n%description\nx\n%check\n`%{pytest_arch}`\n%changelog\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "python-pytest-without-pytest-arch"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn python_pytest_without_pytest_arch_elif_segment_not_covered_1657() {
        // A noarch declaration under two branches of a three-branch
        // condition does not cover an unconditional invocation: the
        // third branch is archful and runs plain `%pytest`. The
        // unmentioned branch is modelled from the walk's segment
        // table, not just from the mentioned segments.
        for spec in [
            "Name: foo\n%if \"%{flavor}\" == \"a\"\nBuildArch: noarch\n%elif \"%{flavor}\" == \"b\"\nBuildRequires: foo\n%else\nBuildArch: noarch\n%endif\n%description\nx\n%check\n%pytest\n%changelog\n",
            "Name: foo\n%if \"%{flavor}\" == \"a\"\nBuildRequires: foo\n%elif \"%{flavor}\" == \"b\"\nBuildArch: noarch\n%else\nBuildArch: noarch\n%endif\n%description\nx\n%check\n%pytest\n%changelog\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "python-pytest-without-pytest-arch");
            assert_eq!(found.len(), 1, "must fire for {spec:?}: {results:?}");
        }
        // Declarations under every branch of the condition jointly
        // cover the invocation: every build is noarch.
        let results = run_mini(
            "Name: foo\n%if \"%{flavor}\" == \"a\"\nBuildArch: noarch\n%elif \"%{flavor}\" == \"b\"\nBuildArch: noarch\n%else\nBuildArch: noarch\n%endif\n%description\nx\n%check\n%pytest\n%changelog\n",
        );
        assert!(
            !has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
    }

    #[test]
    fn python_pytest_without_pytest_arch_elif_arch_branch_not_covered_1657() {
        // A `%pytest_arch` under two branches of a three-branch
        // condition does not cover an unconditional plain invocation:
        // the third branch runs plain `%pytest` with no arch variant.
        let results = run_mini(
            "Name: foo\n%description\nx\n%check\n%if \"%{flavor}\" == \"a\"\n%pytest_arch\n%elif \"%{flavor}\" == \"b\"\n# no arch variant here\n%else\n%pytest_arch\n%endif\n%pytest\n%changelog\n",
        );
        let found = lines_for(&results, "python-pytest-without-pytest-arch");
        assert_eq!(found.len(), 1, "{results:?}");
        // Arch variants under every branch jointly cover it.
        let results = run_mini(
            "Name: foo\n%description\nx\n%check\n%if \"%{flavor}\" == \"a\"\n%pytest_arch\n%elif \"%{flavor}\" == \"b\"\n%pytest_arch\n%else\n%pytest_arch\n%endif\n%pytest\n%changelog\n",
        );
        assert!(
            !has(&results, "python-pytest-without-pytest-arch"),
            "{results:?}"
        );
    }

    #[test]
    fn codequery_spec_plus_invalid_url_divergence() {
        let input =
            include_str!("../../../../tests/parity/cases/codequery-spec/input/codequery.spec");
        let results = run_with(input, &Config::default());
        let summary: Vec<(&str, &str)> = results
            .iter()
            .map(|(c, l)| {
                let level = if l.contains(": E: ") {
                    "E"
                } else if l.contains(": I: ") {
                    "I"
                } else {
                    "W"
                };
                (c.as_str(), level)
            })
            .collect();
        for (check, level) in [
            ("suse-update-desktop-file-deprecated", "W"),
            ("superfluous-%clean-section", "E"),
            ("specfile-warning", "W"),
            ("no-%check-section", "I"),
        ] {
            assert!(
                summary.contains(&(check, level)),
                "missing {level}: {check} in {summary:?}"
            );
        }
        // Deliberate divergence (ledgered): a bare tarball filename is
        // not a URL and is not required to be one, so no `invalid-url`
        // fires here even though the reference emits one.
        let invalid = lines_for(&results, "invalid-url");
        assert!(invalid.is_empty(), "unexpected invalid-url: {invalid:?}");
        let warning = lines_for(&results, "specfile-warning");
        assert_eq!(warning.len(), 1);
        assert!(
            warning[0].contains("Macro expanded in comment on line 20"),
            "line: {}",
            warning[0]
        );
        // #1026: the `%{version}` on line 20 sits in a commented-out
        // URL; every unescaped mention errors (the reference warns).
        let comment = lines_for(&results, "macro-in-comment");
        assert_eq!(comment.len(), 1, "{results:?}");
        assert!(
            comment[0].contains("E: macro-in-comment %{version}"),
            "unexpected: {comment:?}"
        );
    }

    #[test]
    fn superfluous_clean_only_when_body_is_buildroot_removal() {
        // systemd keeps %clean to remove generated files beside the
        // buildroot (rpm#3658); that body does work RPM's own clean
        // logic does not, so it is not superfluous.
        for spec in [
            "Name: foo\n%clean\nrm -rf \\\n    $RPM_BUILD_ROOT \\\n    %{name}.lang \\\n    debugfiles.list\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot}\nrm -f generated.list\n%files\n",
            // A redirection to a real file creates or truncates
            // it: work beyond removing the buildroot, glued to
            // the operand or standing apart alike.
            "Name: foo\n%clean\nrm -rf %{buildroot} 2>cleanup.log\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot}>cleanup.log\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot} > cleanup.log\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot} >>cleanup.log\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot} &>cleanup.log\n%files\n",
            // A comment does not continue onto the next line: a
            // trailing backslash inside one folds nothing, so the
            // removal after it is real work, whether the comment
            // stands alone, trails the buildroot removal, or
            // trails a conditional directive.
            "Name: foo\n%clean\n# generated files \\\nrm -f generated.list\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot} # generated files \\\nrm -f generated.list\n%files\n",
            "Name: foo\n%clean\n%ifarch x86_64 # generated files \\\nrm -f generated.list\n%endif\n%files\n",
            // A quoted `#` is operand text, not a comment.
            "Name: foo\n%clean\nrm -rf %{buildroot} \"# generated files\"\n%files\n",
            // A continuation can start the next physical line
            // inside a word: the `#` there is operand text, not
            // a comment, whether the word is bare, quoted, or
            // held open by an escaped space, and a quote left
            // open across a plain newline keeps it literal too.
            "Name: foo\n%clean\nrm -rf %{buildroot}\\\n#foo\n%files\n",
            "Name: foo\n%clean\nrm -rf \"%{buildroot}\\\n#foo\"\n%files\n",
            "Name: foo\n%clean\nrm -rf \"%{buildroot}\n#foo\"\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot}\\ \\\n#foo\n%files\n",
            // The suffix starting the continuation line joins
            // the word whatever it is: a second buildroot
            // spelling is one longer operand, a quoted word
            // keeps its suffix, and an operator starting the
            // line still separates the command after it. Inside
            // single quotes the backslash is literal, and a `#`
            // after a redirection operator is no harmless
            // target.
            "Name: foo\n%clean\nrm -rf %{buildroot}\\\n%{buildroot}\n%files\n",
            "Name: foo\n%clean\nrm -rf \"%{buildroot}\"\\\n#foo\n%files\n",
            "Name: foo\n%clean\nrm -rf '%{buildroot}\\\n#foo'\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot} 2>\\\n#foo\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot}\\\n; rm -f generated.list\n%files\n",
            // A backslash before trailing whitespace escapes
            // that whitespace, not the newline, and a conditional
            // directive line folds nothing after it: the removal
            // on the next line stands on its own either way.
            "Name: foo\n%clean\nrm -rf \\ \n%{buildroot}\n%files\n",
            "Name: foo\n%clean\n%ifarch x86_64\nrm -rf %{buildroot}\n%endif#c \\\nrm -f generated.list\n%files\n",
            // Shell whitespace is space and tab: a non-breaking
            // space before `#` keeps it inside the operand.
            "Name: foo\n%clean\nrm -rf %{buildroot}\u{a0}# note \\\nrm -f generated.list\n%files\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "superfluous-%clean-section"),
                "spec: {spec:?} unexpected: {results:?}"
            );
        }
        for spec in [
            "Name: foo\n%clean\nrm -rf %{buildroot}\n%files\n",
            "Name: foo\n%clean\n%{?buildroot:%__rm -rf \"%{buildroot}\"}\n%files\n",
            "Name: foo\n%clean\n%files\n",
            "Name: foo\n%clean\nrm -rf \\\n    $RPM_BUILD_ROOT \\\n    %{buildroot}\n%files\n",
            // Conditional directives structure the body whatever
            // their form or separator; the removal under them is
            // still only buildroot removal.
            "Name: foo\n%clean\n%ifarch x86_64\nrm -rf %{buildroot}\n%endif\n%files\n",
            "Name: foo\n%clean\n%ifnarch x86_64\nrm -rf %{buildroot}\n%else\nrm -rf $RPM_BUILD_ROOT\n%endif\n%files\n",
            "Name: foo\n%clean\n%if\t1\nrm -rf %{buildroot}\n%endif\n%files\n",
            "Name: foo\n%clean\n%ifos linux\nrm -rf %{buildroot}\n%elifos darwin\nrm -rf %{buildroot}\n%endif\n%files\n",
            // A redirection that only discards output or dups a
            // descriptor creates nothing.
            "Name: foo\n%clean\nrm -rf %{buildroot} 2>/dev/null\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot} >/dev/null 2>&1\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot} > /dev/null\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot}>/dev/null\n%files\n",
            // An inline comment after the buildroot removal, and
            // a comment whose trailing backslash folds nothing,
            // leave only buildroot removal behind.
            "Name: foo\n%clean\nrm -rf %{buildroot} # remove the buildroot\n%files\n",
            "Name: foo\n%clean\n# generated files \\\nrm -rf %{buildroot}\n%files\n",
            "Name: foo\n%clean\nrm -rf \\\n    %{buildroot} # remove the buildroot\n%files\n",
            // A continuation after whitespace leaves the next
            // line at a word boundary, so a `#` there does open
            // a comment; a continuation inside a word joins the
            // word without inserting a boundary.
            "Name: foo\n%clean\nrm -rf %{buildroot} \\\n# remove the buildroot\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildro\\\not}\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot}\\\n # remove the buildroot\n%files\n",
            "Name: foo\n%clean\nrm -rf %{buildroot} &&\\\nrm -rf $RPM_BUILD_ROOT\n%files\n",
        ] {
            let results = run_mini(spec);
            assert!(
                has(&results, "superfluous-%clean-section"),
                "spec: {spec:?} missing: {results:?}"
            );
        }
    }

    /// The unclosed-`%if` spec the dedup tests below parse: the
    /// in-process `Spec::parse` fails on it, so the bare-path fallback
    /// is armed unless the child already reported the failure.
    const UNTERM_SPEC: &str = "Name:           unterm\nVersion:        1.0\nRelease:        1\n\
         Summary:        unterm\nLicense:        MIT\n%if 0\n\n\
         %description\nunterm\n";

    /// Write a fake `rpm` tool running `body` (a shell script body
    /// after the shebang) into `dir`, so a test controls the child's
    /// stderr and exit status exactly instead of depending on the
    /// live `rpm` on `PATH`.
    #[cfg(unix)]
    fn fake_rpm(dir: &Path, body: &str) {
        use std::os::unix::fs::PermissionsExt;
        let path = dir.join("rpm");
        std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        let mut perms = std::fs::metadata(&path).unwrap().permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&path, perms).unwrap();
        // A just-written script can still be "text file busy" (ETXTBSY)
        // on first spawn under parallel load; settle it so the probe in
        // `SpecCheck::with_tool_dir` sees an exec-ready tool.
        for _ in 0..100 {
            match std::process::Command::new(&path).arg("--version").output() {
                Ok(_) => return,
                Err(e) if e.raw_os_error() == Some(26) => {
                    std::thread::sleep(std::time::Duration::from_millis(1));
                }
                Err(e) => panic!("fake rpm {} failed: {e}", path.display()),
            }
        }
        // Exhaustion must not fall through silently: with the tool
        // never exec-ready, the probe in `SpecCheck::with_tool_dir`
        // treats `rpm` as absent, and the filtered/silent tests
        // below could pass without the child ever running.
        panic!(
            "fake rpm {} never became exec-ready (ETXTBSY) in 100 attempts",
            path.display()
        );
    }

    /// Run `SpecCheck` over the unclosed-`%if` spec with `rpm`
    /// resolved under `tool_dir`, returning the results and the spec
    /// path (the fallback finding's detail).
    fn run_unterm_with_tool_dir(
        tool_dir: &Path,
        config: &Config,
    ) -> (Vec<(String, String)>, String) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("unterm.spec");
        std::fs::write(&path, UNTERM_SPEC).unwrap();
        let pkg = SpecPkg::open(&path).unwrap();
        let mut check = SpecCheck::with_tool_dir(config, Some(tool_dir));
        let mut out = Filter::new(config, Color::for_tty(false)).unwrap();
        check.check_spec(&pkg, config, &mut out);
        (out.results().to_vec(), path.to_string_lossy().into_owned())
    }

    /// #702: one parse failure, one report. The fake `rpm` child's
    /// stderr carries the parse diagnostics and the `can't parse`
    /// summary and it exits non-zero, so the in-process parse failing
    /// on the same spec must not repeat the failure with its bare-path
    /// fallback finding. Hermetic: the child is the fake above, so the
    /// pin holds whatever `rpm` the host carries.
    #[test]
    #[cfg(unix)]
    fn specfile_error_not_duplicated_when_rpm_child_reports() {
        let tools = tempfile::tempdir().unwrap();
        fake_rpm(
            tools.path(),
            r#"for a in "$@"; do if [ "$a" = "--version" ]; then exit 0; fi; done
printf '%s\n' 'error: line 7: unclosed %if' >&2
printf '%s\n' "error: query of specfile failed, can't parse" >&2
exit 1"#,
        );
        let (results, path) = run_unterm_with_tool_dir(tools.path(), &Config::default());
        let errors = lines_for(&results, "specfile-error");
        assert!(
            errors.iter().any(|l| l.contains("can't parse")),
            "child summary missing: {errors:?}"
        );
        assert!(
            errors.iter().all(|l| l.contains("error:")),
            "bare-path fallback repeated the failure: {errors:?}"
        );
        assert!(
            errors.iter().all(|l| !l.contains(&path)),
            "bare-path fallback repeated the failure: {errors:?}"
        );
    }

    /// #702: a child emitting only non-fatal artefacts (an unknown-tag
    /// line, with a successful exit and no `can't parse` summary) has
    /// not reported the fatal failure the in-process parse hits, so
    /// the fallback still fires alongside the artefact.
    #[test]
    #[cfg(unix)]
    fn specfile_error_fallback_fires_when_child_reports_only_artefacts() {
        let tools = tempfile::tempdir().unwrap();
        fake_rpm(
            tools.path(),
            r#"for a in "$@"; do if [ "$a" = "--version" ]; then exit 0; fi; done
printf '%s\n' 'error: line 3: Unknown tag: Frobnicate' >&2
exit 0"#,
        );
        let (results, path) = run_unterm_with_tool_dir(tools.path(), &Config::default());
        let errors = lines_for(&results, "specfile-error");
        assert!(
            errors.iter().any(|l| l.contains("Unknown tag")),
            "child artefact missing: {errors:?}"
        );
        assert!(
            errors.iter().any(|l| l.contains(&path)),
            "fallback silenced by a non-fatal artefact: {errors:?}"
        );
    }

    /// #702: filter-suppressed child diagnostics are not a report.
    /// The filter pattern suppresses both child lines, while the
    /// bare-path fallback (a different match string) survives it, so
    /// the fallback fires and carries the failure alone.
    #[test]
    #[cfg(unix)]
    fn specfile_error_fallback_fires_when_child_lines_are_filtered() {
        let tools = tempfile::tempdir().unwrap();
        fake_rpm(
            tools.path(),
            r#"for a in "$@"; do if [ "$a" = "--version" ]; then exit 0; fi; done
printf '%s\n' 'error: childparse line 7: unclosed %if' >&2
printf '%s\n' "error: childparse query of specfile failed, can't parse" >&2
exit 1"#,
        );
        let config = Config {
            filters: vec!["childparse".to_string()],
            ..Config::default()
        };
        let (results, path) = run_unterm_with_tool_dir(tools.path(), &config);
        let errors = lines_for(&results, "specfile-error");
        assert!(
            errors.iter().all(|l| !l.contains("childparse")),
            "suppressed child lines leaked: {errors:?}"
        );
        assert_eq!(errors.len(), 1, "the lone fallback expected: {results:?}");
        assert!(
            errors[0].contains(&path),
            "fallback detail is the spec path: {}",
            errors[0]
        );
    }

    /// #702: a silent `rpm` child (successful exit, no output) reports
    /// nothing, so the in-process parse failure keeps its fallback
    /// finding.
    #[test]
    #[cfg(unix)]
    fn specfile_error_fallback_fires_when_rpm_child_is_silent() {
        let tools = tempfile::tempdir().unwrap();
        fake_rpm(tools.path(), "exit 0");
        let (results, path) = run_unterm_with_tool_dir(tools.path(), &Config::default());
        let errors = lines_for(&results, "specfile-error");
        assert_eq!(errors.len(), 1, "the lone fallback expected: {results:?}");
        assert!(
            errors[0].contains(&path),
            "fallback detail is the spec path: {}",
            errors[0]
        );
    }

    /// #702: undecodable child stderr reports an encoding failure,
    /// a distinct finding from a parse failure, so the in-process
    /// parse failure still gets its fallback finding alongside it.
    #[test]
    #[cfg(unix)]
    fn specfile_error_fallback_fires_when_child_stderr_is_not_utf8() {
        let tools = tempfile::tempdir().unwrap();
        fake_rpm(
            tools.path(),
            r#"for a in "$@"; do if [ "$a" = "--version" ]; then exit 0; fi; done
printf '\377\n' >&2
exit 1"#,
        );
        let (results, path) = run_unterm_with_tool_dir(tools.path(), &Config::default());
        let errors = lines_for(&results, "specfile-error");
        assert!(
            errors.iter().any(|l| l.contains("invalid utf-8")),
            "encoding failure missing: {errors:?}"
        );
        assert!(
            errors.iter().any(|l| l.contains(&path)),
            "fallback silenced by an encoding failure: {errors:?}"
        );
    }

    /// #702: with no `rpm` tool the child reports nothing, so the
    /// in-process parse failure keeps its fallback finding -- the dedup
    /// must not silence the only report of the failure.
    #[test]
    fn specfile_error_fallback_fires_without_rpm() {
        let empty = tempfile::tempdir().unwrap();
        let config = Config::default();
        let (results, path) = run_unterm_with_tool_dir(empty.path(), &config);
        let errors = lines_for(&results, "specfile-error");
        assert_eq!(errors.len(), 1, "the lone fallback expected: {results:?}");
        assert!(
            errors[0].contains(&path),
            "fallback detail is the spec path: {}",
            errors[0]
        );
    }

    /// A minimal spec scaffold for the `parse-time-cpu-count` tests:
    /// `pre` goes into the preamble (before `%description`), `build`
    /// becomes the `%build` section body.
    fn cpu_count_spec(pre: &str, build: &str) -> String {
        let mut text = String::new();
        text.push_str(pre);
        text.push_str(
            "Name:           wobble\n\
             Version:        1.0\n\
             Release:        1\n\
             Summary:        Wobble\n\
             License:        MIT\n\
             \n\
             %description\n\
             Wobble.\n\
             \n\
             %build\n",
        );
        text.push_str(build);
        text.push('\n');
        text
    }

    fn cpu_count_lines(results: &[(String, String)]) -> Vec<String> {
        lines_for(results, "parse-time-cpu-count")
    }

    #[test]
    fn parse_time_cpu_count_firing_forms_and_spec_define_override() {
        // The firing forms and the spec-define override are sequenced
        // in one test on purpose: parsing a spec pushes its `%define`s
        // into the process-global macro context, where they outlive
        // the parse, so after the override spec has been parsed the
        // context no longer shows the host's own `%jobs` state and no
        // other test in the process could judge `%jobs` against it.
        // The firing forms therefore run first; no other test judges
        // `%jobs`.
        for form in [
            "echo %jobs",
            "make -j%jobs",
            "echo %{_smp_build_ncpus}",
            "echo %{_smp_build_nthreads}",
            "echo %{?jobs}",
            "echo %{?jobs:-n %jobs}",
        ] {
            let results = run_with(&cpu_count_spec("", form), &Config::default());
            let hits = cpu_count_lines(&results);
            assert_eq!(hits.len(), 1, "form {form:?}: {hits:?}");
            assert!(hits[0].contains("7182818284"), "form {form:?}: {}", hits[0]);
        }

        // A spec's own `%define jobs ${RPM_BUILD_NCPUS}` is the
        // run-time mapping: defined at spec level it overrides the
        // command-line-level sentinel, so even the conditional forms
        // store the shell variable, not a number.
        let build = "echo %jobs\necho %{?jobs:-n %jobs}";
        let results = run_with(
            &cpu_count_spec("%define jobs ${RPM_BUILD_NCPUS}\n", build),
            &Config::default(),
        );
        assert!(cpu_count_lines(&results).is_empty(), "{results:?}");

        // The `%global` form of a spec's own define sits above the
        // sentinel too: the stored expansion is the spec's own value.
        // The override is confined to `jobs`, the macro this test
        // already sacrifices: a `%global` lands in the process-global
        // context and outlives the parse, so overriding
        // `_smp_build_ncpus` here would leave it redefined for later
        // tests in the process.
        let results = run_with(
            &cpu_count_spec("%global jobs 42\n", "echo %jobs"),
            &Config::default(),
        );
        assert!(cpu_count_lines(&results).is_empty(), "{results:?}");
    }

    #[test]
    fn parse_time_cpu_count_embedded_sentinel_number_is_silent() {
        // A longer number merely containing the sentinel's digits is
        // not a stored expansion: the sentinel matches as a token
        // only, in the raw-spec disqualification and in the parsed
        // text alike. The real expansion on the next line still
        // fires, under the first candidate.
        let results = run_with(
            &cpu_count_spec("", "echo 97182818284\necho %{_smp_build_ncpus}"),
            &Config::default(),
        );
        let hits = cpu_count_lines(&results);
        assert_eq!(hits.len(), 1, "{results:?}");
        assert!(hits[0].contains("7182818284"), "{}", hits[0]);
    }

    #[test]
    fn parse_time_cpu_count_dead_branch_stays_silent() {
        // A `%jobs` use in the never-taken branch of an `%if` is not
        // stored, and neither is one in a dead `%else` branch; the
        // live branch of the second spec carries no macro at all.
        let spec = cpu_count_spec("", "echo live\n%if 0\necho %{_smp_build_ncpus}\n%endif");
        let results = run_with(&spec, &Config::default());
        assert!(cpu_count_lines(&results).is_empty(), "{results:?}");
        let build = "%if 1\necho live\n%else\necho %{jobs}\n%endif";
        let results = run_with(&cpu_count_spec("", build), &Config::default());
        assert!(cpu_count_lines(&results).is_empty(), "{results:?}");
    }

    #[test]
    fn parse_time_cpu_count_escaped_and_run_time_forms_stay_silent() {
        for form in [
            // Escaped: stored literally, never expanded.
            "echo %%jobs",
            // A constant conditional body: the *value* of jobs is
            // discarded, so nothing parse-time is stored.
            "echo %{?jobs:-n 4}",
            // The run-time forms the tag description recommends.
            "echo %{?_smp_mflags}",
            "make ${RPM_BUILD_NCPUS}",
        ] {
            let results = run_with(&cpu_count_spec("", form), &Config::default());
            assert!(
                cpu_count_lines(&results).is_empty(),
                "form {form:?}: {results:?}"
            );
        }
    }

    #[test]
    fn parse_time_cpu_count_comment_in_script_section_fires() {
        // Comments inside script sections are stored (and expanded),
        // so a job-count macro in one stores the number too.
        let results = run_with(
            &cpu_count_spec("", "# pin workers to %{_smp_build_ncpus}\necho ok"),
            &Config::default(),
        );
        assert_eq!(cpu_count_lines(&results).len(), 1, "{results:?}");
    }

    #[test]
    fn parse_time_cpu_count_literal_sentinel_in_spec_does_not_fire() {
        // The sentinel is chosen outside the raw spec's own text: a
        // literal 7182818284 is not a finding, and a real expansion in
        // the same spec is reported under the bumped sentinel instead.
        let literal_only = run_with(&cpu_count_spec("", "echo 7182818284"), &Config::default());
        assert!(
            cpu_count_lines(&literal_only).is_empty(),
            "{literal_only:?}"
        );
        let mixed = run_with(
            &cpu_count_spec("", "echo 7182818284\necho %{_smp_build_ncpus}"),
            &Config::default(),
        );
        let hits = cpu_count_lines(&mixed);
        assert_eq!(hits.len(), 1, "{mixed:?}");
        assert!(hits[0].contains("17182818284"), "{}", hits[0]);
    }

    #[test]
    fn parse_time_cpu_count_parallel_checks_match_serial() {
        // The sentinel sequence (probe, defines, parse, pops) runs
        // against the process-global macro context; concurrent checks
        // must reproduce the serial result exactly -- a leaked define
        // or pop would change the stored text a sibling worker's parse
        // produces. The fixture uses the `%_smp_build_*` pair rather
        // than `%jobs`: a spec-level `%define jobs` parsed anywhere in
        // the process outlives its parse in the global context (see
        // the firing-forms test), so `%jobs` outcomes depend on
        // process history, not on this sequence's locking.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("race.spec");
        std::fs::write(
            &path,
            cpu_count_spec("", "echo %{_smp_build_ncpus} %{_smp_build_nthreads}"),
        )
        .unwrap();
        let config = Config::default();
        let baseline = run_spec_at(&path, &config);
        assert_eq!(cpu_count_lines(&baseline).len(), 1, "{baseline:?}");
        let mismatches: Vec<String> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..8)
                .map(|_| {
                    scope.spawn(|| {
                        let mut bad = Vec::new();
                        for round in 0..10 {
                            if run_spec_at(&path, &config) != baseline {
                                bad.push(format!("round {round} diverged"));
                            }
                        }
                        bad
                    })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect()
        });
        assert!(mismatches.is_empty(), "{mismatches:?}");
    }

    /// `check_invalid_url` defines `_sourcedir`, parses the spec and
    /// pops the define, all against the process-global macro context.
    /// Run distinct specs through the check concurrently and require
    /// every parallel result to equal the serial one. Each fixture's
    /// `Source` URLs embed `%{_sourcedir}`, so a sibling worker's define
    /// leaking into a parse changes that parse's `invalid-url` lines and
    /// breaks the equality.
    #[test]
    fn parallel_spec_checks_match_serial_results() {
        const WORKERS: usize = 8;
        const ROUNDS: usize = 20;
        const SOURCES: usize = 24;

        // One fixture spec per worker, each in its own directory, so
        // every worker's `_sourcedir` differs from the others'.
        let mut dirs = Vec::new();
        let mut paths = Vec::new();
        for w in 0..WORKERS {
            let dir = tempfile::tempdir().unwrap();
            let mut text = String::new();
            text.push_str("Name:           wobble\n");
            text.push_str("Version:        1.0\n");
            text.push_str("Release:        1\n");
            text.push_str("Summary:        Wobble\n");
            text.push_str("License:        MIT\n");
            for s in 0..SOURCES {
                text.push_str(&format!(
                    "Source{s}:        http://%{{_sourcedir}}/f{s}.tar.gz\n"
                ));
            }
            text.push_str("\n%description\nWobble.\n");
            let path = dir.path().join(format!("race{w}.spec"));
            std::fs::write(&path, &text).unwrap();
            dirs.push(dir);
            paths.push(path);
        }

        // Serial baselines. The fixture must yield one `invalid-url` per
        // source, all naming a single source directory, and the directory
        // must differ between fixtures -- otherwise the parallel
        // comparison below could not observe a leaked define.
        let config = Config::default();
        let baselines: Vec<Vec<(String, String)>> =
            paths.iter().map(|p| run_spec_at(p, &config)).collect();
        let mut prefixes = Vec::new();
        for baseline in &baselines {
            let invalid = lines_for(baseline, "invalid-url");
            assert_eq!(invalid.len(), SOURCES, "baseline: {invalid:?}");
            // librpm's source iteration order varies by version, so
            // pick the Source0 line explicitly instead of assuming it
            // heads the list.
            let first = invalid
                .iter()
                .find(|line| line.contains("Source0:"))
                .expect("baseline carries a Source0 finding");
            let prefix = first
                .split("http://")
                .nth(1)
                .and_then(|rest| rest.rsplit_once("/f0.tar.gz"))
                .map(|(prefix, _)| prefix.to_string())
                .expect("invalid-url line carries the expanded URL");
            assert!(
                invalid.iter().all(|l| l.contains(&prefix)),
                "all findings share one sourcedir: {invalid:?}"
            );
            prefixes.push(prefix);
        }
        let mut unique = prefixes.clone();
        unique.sort();
        unique.dedup();
        assert_eq!(unique.len(), WORKERS, "fixture sourcedirs must differ");

        // Parallel rounds: each worker re-checks only its own spec and
        // must reproduce its serial baseline exactly, every round.
        let mismatches: Vec<String> = std::thread::scope(|scope| {
            let handles: Vec<_> = paths
                .iter()
                .zip(&baselines)
                .map(|(path, baseline)| {
                    scope.spawn(move || {
                        let config = Config::default();
                        let mut bad = Vec::new();
                        for round in 0..ROUNDS {
                            let results = run_spec_at(path, &config);
                            if results != *baseline {
                                bad.push(format!(
                                    "{path:?} round {round} diverged from the serial baseline"
                                ));
                            }
                        }
                        bad
                    })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect()
        });
        assert!(
            mismatches.is_empty(),
            "parallel spec checks diverged:\n{}",
            mismatches.join("\n")
        );
    }

    #[test]
    fn invalid_url_only_fires_for_malformed_urls() {
        fn spec_with(source_line: &str) -> String {
            format!(
                "Name:           wobble\nVersion:        1.0\nRelease:        1\n\
                 Summary:        Wobble\nLicense:        MIT\n{source_line}\n\n\
                 %description\nWobble.\n"
            )
        }
        // Bare filename: not a URL and not required to be one — no finding.
        let results = run_with(
            &spec_with("Source0:        codequery-0.08.tar.gz"),
            &Config::default(),
        );
        assert!(
            lines_for(&results, "invalid-url").is_empty(),
            "bare filename must not warn: {results:?}"
        );
        // Scheme present but empty netloc: a malformed URL — warns.
        let results = run_with(&spec_with("Source0:        http://"), &Config::default());
        let invalid = lines_for(&results, "invalid-url");
        assert_eq!(
            invalid.len(),
            1,
            "expected one invalid-url, got: {invalid:?}"
        );
        assert!(
            invalid[0].contains("W: invalid-url Source0: http://"),
            "line: {}",
            invalid[0]
        );
        // Well-formed URL: no finding.
        let results = run_with(
            &spec_with("Source0:        https://example.com/foo-1.0.tar.gz"),
            &Config::default(),
        );
        assert!(
            lines_for(&results, "invalid-url").is_empty(),
            "valid URL must not warn: {results:?}"
        );
        // A `?`/`#` directly after `://` is not a netloc either
        // (urlparse yields an empty netloc there): both warn.
        for url in ["http://?query", "http://#frag"] {
            let results = run_with(
                &spec_with(&format!("Source0:        {url}")),
                &Config::default(),
            );
            assert_eq!(
                lines_for(&results, "invalid-url").len(),
                1,
                "expected one invalid-url for {url}: {results:?}"
            );
        }
        // A leading slash after `://` is an empty netloc even when
        // the parse fails for another reason (WHATWG reads the first
        // path segment as IPv4 and fails on 999): warns.
        let results = run_with(
            &spec_with("Source0:        http:///127.0.0.999/foo.tar.gz"),
            &Config::default(),
        );
        assert_eq!(
            lines_for(&results, "invalid-url").len(),
            1,
            "expected one invalid-url for http:///127.0.0.999/foo.tar.gz: {results:?}"
        );
        // An authority with no host at all warns too, even when the
        // old text netloc was non-empty (`:80`, `@`): the `url`
        // crate reports an empty host there.
        for url in ["http://:80/", "http://@/", "http://user@:80/"] {
            let results = run_with(
                &spec_with(&format!("Source0:        {url}")),
                &Config::default(),
            );
            assert_eq!(
                lines_for(&results, "invalid-url").len(),
                1,
                "expected one invalid-url for {url}: {results:?}"
            );
        }
        // An authority the parser rejects (bad port, unterminated
        // IPv6) stays silent here: the spec rule is netloc presence
        // only, and the reference's text netloc is non-empty.
        for url in ["http://example.com:99999/", "http://[::1/"] {
            let results = run_with(
                &spec_with(&format!("Source0:        {url}")),
                &Config::default(),
            );
            assert!(
                lines_for(&results, "invalid-url").is_empty(),
                "malformed authority must stay silent in the spec check for {url}: {results:?}"
            );
        }
        // The malformed-URL rule is not Source-only: Patch warns too.
        let results = run_with(&spec_with("Patch0:         http://"), &Config::default());
        let invalid = lines_for(&results, "invalid-url");
        assert_eq!(
            invalid.len(),
            1,
            "expected one invalid-url, got: {invalid:?}"
        );
        assert!(
            invalid[0].contains("W: invalid-url Patch0: http://"),
            "line: {}",
            invalid[0]
        );
    }

    /// A missing `rpm` must not abort the run. `rpm` is only needed by
    /// `check_specfile_error`, and the reference gates that on there being a
    /// spec file (SpecCheck.py:224-227), so a binary-only lint never reaches
    /// it. Constructing SpecCheck in an empty tool dir must not panic.
    #[test]
    fn spec_check_constructs_without_rpm() {
        let empty = tempfile::TempDir::new().expect("tmpdir");
        let config = Config::default();
        let mut check = SpecCheck::with_tool_dir(&config, Some(empty.path()));
        let spec_path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/codequery-0.08.tar.gz");
        if !spec_path.is_file() {
            return; // fixture absent; nothing to assert
        }
        let pkg = SpecPkg::open(&spec_path).expect("spec opens");
        let mut filter = Filter::new(&config, Color::for_tty(false)).unwrap();
        // No panic, and no finding invented from the absent tool.
        check.check_spec(&pkg, &config, &mut filter);
        assert!(
            !filter.results().iter().any(|(n, _)| n == "spec-file-error"),
            "absent rpm should skip rather than fabricate: {:?}",
            filter.results()
        );
    }
    // ---- Cannibalized reference emission tests (test_speccheck.py) ----
    //
    // Each pins a per-finding emission the reference tests but the port
    // left unpinned, with hand-built specs. The `refNNN` suffix is the
    // test_speccheck.py line number at pinned 84848c05.

    /// Write raw `bytes` as `test.spec` and run `SpecCheck` over it, for
    /// inputs that are not valid UTF-8.
    fn run_mini_bytes(bytes: &[u8]) -> Vec<(String, String)> {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.spec");
        std::fs::write(&path, bytes).unwrap();
        let config = config_mini();
        let pkg = SpecPkg::open(&path).unwrap();
        let mut check = SpecCheck::new(&config);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_spec(&pkg, &config, &mut out);
        out.results().to_vec()
    }

    /// Drive `check_source` over a synthetic source package: the header of
    /// a real fixture RPM with the file list replaced by `files`.
    fn run_source(files: Vec<crate::pkg::pkgfile::PkgFile>) -> Vec<(String, String)> {
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/parity/pkg/inputs/w6-tmpfiles-1.0-1.noarch.rpm");
        let config = config_mini();
        let mut pkg = Pkg::open_no_extract(&fixture).expect("open fixture header");
        pkg.files = files;
        let mut check = SpecCheck::new(&config);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_source(&pkg, &config, &mut out);
        out.results().to_vec()
    }

    #[test]
    fn no_spec_file_fires_error_ref88() {
        let results = run_source(vec![]);
        let lines = lines_for(&results, "no-spec-file");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("E: no-spec-file"), "line: {}", lines[0]);
    }

    #[test]
    fn invalid_spec_name_fires_error_ref106() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("mismatched.spec");
        std::fs::write(&path, "Name: foo\n").unwrap();
        let results = run_source(vec![crate::pkg::pkgfile::PkgFile {
            name: "mismatched.spec".to_string(),
            path: path.to_string_lossy().to_string(),
            ..Default::default()
        }]);
        let lines = lines_for(&results, "invalid-spec-name");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("E: invalid-spec-name"),
            "line: {}",
            lines[0]
        );
    }

    /// Write a payload spec file (name + contents) into `dir` and return
    /// its `PkgFile`, for `check_source` name-consistency tests. The
    /// synthetic source package's header name is `w6-tmpfiles`.
    fn source_spec(
        dir: &tempfile::TempDir,
        name: &str,
        text: &str,
    ) -> crate::pkg::pkgfile::PkgFile {
        let path = dir.path().join(name);
        std::fs::write(&path, text).unwrap();
        crate::pkg::pkgfile::PkgFile {
            name: name.to_string(),
            path: path.to_string_lossy().to_string(),
            ..Default::default()
        }
    }

    #[test]
    fn invalid_spec_name_quiet_for_flavour_shaped_source() {
        // The multibuild artefact: the container (header) name is
        // the build job's, the payload spec is self-consistent — its file
        // name matches its own `Name:` — so nothing fires.
        let dir = tempfile::tempdir().unwrap();
        let results = run_source(vec![source_spec(
            &dir,
            "selfnamed.spec",
            "Name: selfnamed\nVersion: 1\n",
        )]);
        assert!(!has(&results, "invalid-spec-name"), "results: {results:?}");
    }

    #[test]
    fn invalid_spec_name_quiet_when_file_matches_the_header_only() {
        // The file name matches the container (header) name, but the
        // spec declares a different name for itself: the header match
        // alone keeps it quiet — the finding fires only when the file
        // matches neither the header nor a declared name.
        let dir = tempfile::tempdir().unwrap();
        let results = run_source(vec![source_spec(
            &dir,
            "w6-tmpfiles.spec",
            "Name: renamed\nVersion: 1\n",
        )]);
        assert!(!has(&results, "invalid-spec-name"), "results: {results:?}");
    }

    #[test]
    fn invalid_spec_name_quiet_for_matching_declared_name() {
        let dir = tempfile::tempdir().unwrap();
        let results = run_source(vec![source_spec(
            &dir,
            "w6-tmpfiles.spec",
            "Name: w6-tmpfiles\nVersion: 1\n",
        )]);
        assert!(!has(&results, "invalid-spec-name"), "results: {results:?}");
    }

    #[test]
    fn invalid_spec_name_macro_name_resolves_to_a_pattern() {
        // A macro-valued `Name:` expands to a pattern: the undefined
        // macro is unconstrained and the literal tail anchors the
        // pattern, so a file named after the composed name stays quiet
        // while an unrelated file name still fires.
        let dir = tempfile::tempdir().unwrap();
        let matching = run_source(vec![source_spec(
            &dir,
            "w6-tmpfiles.spec",
            "Name: %{flavour}tmpfiles\nVersion: 1\n",
        )]);
        assert!(
            !has(&matching, "invalid-spec-name"),
            "results: {matching:?}"
        );
        let other = run_source(vec![source_spec(
            &dir,
            "other.spec",
            "Name: %{flavour}tmpfiles\nVersion: 1\n",
        )]);
        assert_eq!(
            lines_for(&other, "invalid-spec-name").len(),
            1,
            "results: {other:?}"
        );
    }

    #[test]
    fn invalid_spec_name_conditional_names_are_declared() {
        // A multibuild spec declares one `Name:` per flavour branch;
        // the payload file is named after one of them (the base), so
        // the flavour-shaped source stays quiet, while a file named
        // after no declared branch still fires.
        let dir = tempfile::tempdir().unwrap();
        let text = "%if 1\nName: cond\n%endif\nVersion: 1\n";
        let quiet = run_source(vec![source_spec(&dir, "cond.spec", text)]);
        assert!(!has(&quiet, "invalid-spec-name"), "results: {quiet:?}");
        let firing = run_source(vec![source_spec(&dir, "other.spec", text)]);
        assert_eq!(
            lines_for(&firing, "invalid-spec-name").len(),
            1,
            "results: {firing:?}"
        );
    }

    #[test]
    fn invalid_spec_name_quiet_for_macro_composed_flavour() {
        // The dominant multibuild shape: the payload pins
        // `%global flavor`, the suffix macro branches on it and the
        // `Name:` composes base + suffix (the ImageMagick shape). The
        // payload file keeps the base name — a name the declarations
        // produce — so the flavour-shaped source stays quiet.
        let dir = tempfile::tempdir().unwrap();
        let text = "%global flavor config_open%{nil}\n\
                    %if \"%{flavor}\" == \"\"\n%define nsuffix %nil\n\
                    %else\n%define nsuffix -%{flavor}\n%endif\n\
                    Name: base%{?nsuffix}\nVersion: 1\n";
        let results = run_source(vec![source_spec(&dir, "base.spec", text)]);
        assert!(!has(&results, "invalid-spec-name"), "results: {results:?}");
    }

    #[test]
    fn invalid_spec_name_fires_when_template_produces_no_match() {
        // A macro-composed `Name:` still judges the file: a payload
        // file named after nothing the declarations can produce is
        // the genuine misnaming and fires.
        let dir = tempfile::tempdir().unwrap();
        let text = "%define sfx -x\nName: base%{?sfx}\nVersion: 1\n";
        let results = run_source(vec![source_spec(&dir, "stray.spec", text)]);
        assert_eq!(
            lines_for(&results, "invalid-spec-name").len(),
            1,
            "results: {results:?}"
        );
    }

    #[test]
    fn invalid_spec_name_fires_when_file_matches_neither_name() {
        // The payload file is named after neither the header nor any
        // name the spec declares: the genuine misnaming fires.
        let dir = tempfile::tempdir().unwrap();
        let results = run_source(vec![source_spec(
            &dir,
            "stray.spec",
            "Name: renamed\nVersion: 1\n",
        )]);
        let lines = lines_for(&results, "invalid-spec-name");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("E: invalid-spec-name"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn invalid_spec_name_unconstrained_declaration_falls_back_to_the_header() {
        // A `Name:` the preamble cannot determine — a macro it does
        // not define — leaves the header-name comparison in charge:
        // the header-named file stays quiet, any other file fires.
        let dir = tempfile::tempdir().unwrap();
        let text = "Name: %{pypi_name}\nVersion: 1\n";
        let quiet = run_source(vec![source_spec(&dir, "w6-tmpfiles.spec", text)]);
        assert!(!has(&quiet, "invalid-spec-name"), "results: {quiet:?}");
        let firing = run_source(vec![source_spec(&dir, "other.spec", text)]);
        assert_eq!(
            lines_for(&firing, "invalid-spec-name").len(),
            1,
            "results: {firing:?}"
        );
    }

    #[test]
    fn invalid_spec_name_nameless_preamble_uses_the_header_name() {
        // No `Name:` in the preamble at all: the header-name
        // comparison decides, as it did before declared names were
        // consulted.
        let dir = tempfile::tempdir().unwrap();
        let text = "Version: 1\nSummary: x\n";
        let quiet = run_source(vec![source_spec(&dir, "w6-tmpfiles.spec", text)]);
        assert!(!has(&quiet, "invalid-spec-name"), "results: {quiet:?}");
        let firing = run_source(vec![source_spec(&dir, "other.spec", text)]);
        assert_eq!(
            lines_for(&firing, "invalid-spec-name").len(),
            1,
            "results: {firing:?}"
        );
    }

    #[test]
    fn invalid_spec_name_quiet_for_pattern_only_match() {
        // The payload file is named after a name only the declared
        // pattern produces — the header names a different
        // package — and the pattern alone keeps it quiet.
        let dir = tempfile::tempdir().unwrap();
        let results = run_source(vec![source_spec(
            &dir,
            "footmpfiles.spec",
            "Name: %{flavour}tmpfiles\nVersion: 1\n",
        )]);
        assert!(!has(&results, "invalid-spec-name"), "results: {results:?}");
    }

    #[test]
    fn invalid_spec_name_two_branch_union() {
        // A multibuild spec declares one `Name:` per conditional
        // branch; the accepted set is the union over both branches,
        // so a payload file named after either branch stays quiet
        // and a file named after neither fires.
        let dir = tempfile::tempdir().unwrap();
        let text = "%if 1\nName: alpha\n%else\nName: beta\n%endif\nVersion: 1\n";
        for name in ["alpha.spec", "beta.spec"] {
            let results = run_source(vec![source_spec(&dir, name, text)]);
            assert!(
                !has(&results, "invalid-spec-name"),
                "{name} results: {results:?}"
            );
        }
        let firing = run_source(vec![source_spec(&dir, "stray.spec", text)]);
        assert_eq!(
            lines_for(&firing, "invalid-spec-name").len(),
            1,
            "results: {firing:?}"
        );
    }

    #[test]
    fn invalid_spec_name_mixed_declarations_judge_by_the_constrained_one() {
        // One declaration's name is determinable, the other's is
        // not: the unconstrained declaration constrains nothing and
        // is set aside, so the determinable one judges — a file
        // named after it stays quiet even though the header names a
        // different package, and a file named after neither fires.
        let dir = tempfile::tempdir().unwrap();
        let text = "%if 1\nName: cond\n%endif\nName: %{pypi_name}\nVersion: 1\n";
        let quiet = run_source(vec![source_spec(&dir, "cond.spec", text)]);
        assert!(!has(&quiet, "invalid-spec-name"), "results: {quiet:?}");
        let header = run_source(vec![source_spec(&dir, "w6-tmpfiles.spec", text)]);
        assert!(!has(&header, "invalid-spec-name"), "results: {header:?}");
        let firing = run_source(vec![source_spec(&dir, "other.spec", text)]);
        assert_eq!(
            lines_for(&firing, "invalid-spec-name").len(),
            1,
            "results: {firing:?}"
        );
    }

    #[test]
    fn invalid_spec_name_mixed_macro_definitions_keep_the_concrete_name() {
        // A macro defined literally in one declaration and
        // undeterminably in another: the concrete name the preamble
        // does determine judges \u2014 a file named after it stays quiet
        // even though the header names a different package, and a
        // file named after neither fires.
        let dir = tempfile::tempdir().unwrap();
        let text = "%define v one\n%define v %(shell)\nName: %{v}\nVersion: 1\n";
        let quiet = run_source(vec![source_spec(&dir, "one.spec", text)]);
        assert!(!has(&quiet, "invalid-spec-name"), "results: {quiet:?}");
        let firing = run_source(vec![source_spec(&dir, "other.spec", text)]);
        assert_eq!(
            lines_for(&firing, "invalid-spec-name").len(),
            1,
            "results: {firing:?}"
        );
    }

    #[test]
    fn invalid_spec_name_suffixed_branch_union() {
        // Each conditional branch pins its own suffix; a payload
        // file named after either branch's suffixed name stays
        // quiet, and a file named after neither fires.
        let dir = tempfile::tempdir().unwrap();
        let text =
            "%if 0\n%global sfx -a\n%else\n%global sfx -b\n%endif\nName: pkg%{sfx}\nVersion: 1\n";
        for name in ["pkg-a.spec", "pkg-b.spec"] {
            let results = run_source(vec![source_spec(&dir, name, text)]);
            assert!(
                !has(&results, "invalid-spec-name"),
                "{name} results: {results:?}"
            );
        }
        let firing = run_source(vec![source_spec(&dir, "pkg-c.spec", text)]);
        assert_eq!(
            lines_for(&firing, "invalid-spec-name").len(),
            1,
            "results: {firing:?}"
        );
    }

    #[test]
    fn invalid_spec_name_branch_undefine_keeps_the_defined_name() {
        // A `%undefine` inside a conditional branch removes the
        // macro for that branch's reading only: the name the other
        // reading defines still judges, so a file named after it
        // stays quiet even though the header names a different
        // package, and a file named after neither fires.
        let dir = tempfile::tempdir().unwrap();
        let text = "%define v one\n%if 0\n%undefine v\n%endif\nName: %{v}\nVersion: 1\n";
        let quiet = run_source(vec![source_spec(&dir, "one.spec", text)]);
        assert!(!has(&quiet, "invalid-spec-name"), "results: {quiet:?}");
        let firing = run_source(vec![source_spec(&dir, "other.spec", text)]);
        assert_eq!(
            lines_for(&firing, "invalid-spec-name").len(),
            1,
            "results: {firing:?}"
        );
    }

    // ----- #1020 silent constructs -----

    #[test]
    fn subpackage_without_files_fires_1020() {
        let results = run_mini(
            "Name: zig\n%package libs\nSummary: libs\n%description libs\nlibs\n%files\n/usr/bin/zig\n",
        );
        let lines = lines_for(&results, "subpackage-without-files");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("%package libs"), "{lines:?}");
    }

    #[test]
    fn subpackage_without_files_n_form_fires_1020() {
        let results = run_mini("Name: foo\n%package -n foo-tools\nSummary: t\n");
        let lines = lines_for(&results, "subpackage-without-files");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("%package -n foo-tools"), "{lines:?}");
    }

    #[test]
    fn subpackage_with_files_is_quiet_1020() {
        // An empty %files section still names the subpackage.
        let results = run_mini(
            "Name: foo\n%package doc\nSummary: d\n%description doc\nd\n%files doc\n%files\n/usr/bin/foo\n",
        );
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
        // `%files -f` names the subpackage too.
        let results = run_mini(
            "Name: foo\n%package doc\nSummary: d\n%description doc\nd\n%files -f list doc\n",
        );
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
        // The main package without %files is out of scope.
        let results = run_mini("Name: foo\nSummary: x\n");
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn subpackage_python_files_cover_1020() {
        let results = run_mini(
            "Name: python-foo\n%package converters\nSummary: c\n%description converters\nc\n%files %{python_files converters}\n",
        );
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
        // A different python_files name does not cover it.
        let results = run_mini(
            "Name: python-foo\n%package converters\nSummary: c\n%description converters\nc\n%files %{python_files other}\n",
        );
        assert!(has(&results, "subpackage-without-files"), "{results:?}");
    }

    #[test]
    fn subpackage_macro_short_forms_match_1020() {
        // A macro-built short name binds the same way on the
        // `%package` and `%files` sides, whichever conditional
        // definition wins.
        let results = run_mini(
            "Name: budgie\n%define nsuffix openSUSE\n%define nsuffix SLE\n%package %{nsuffix}\nSummary: s\n%files %{nsuffix}\n/usr/share/x\n",
        );
        assert!(
            lines_for(&results, "subpackage-without-files").is_empty(),
            "{results:?}"
        );
    }

    #[test]
    fn subpackage_unresolvable_main_name_suffix_quiet_1020() {
        // When `Name:` itself does not expand, whether `%files data`
        // covers `-n %{pname}-data` is undecidable: quiet. With a
        // known main name the same shape is a real miss and fires.
        let results = run_mini(
            "Name: %{pname}%{?my_suffix}\n%define pname elk\n%package -n %{pname}-data\nSummary: s\n%files data\n/usr/share/x\n",
        );
        assert!(
            lines_for(&results, "subpackage-without-files").is_empty(),
            "{results:?}"
        );
        let results =
            run_mini("Name: foo\n%package -n bar-data\nSummary: s\n%files data\n/usr/share/x\n");
        assert_eq!(
            lines_for(&results, "subpackage-without-files").len(),
            1,
            "{results:?}"
        );
    }

    #[test]
    fn subpackage_python_files_nested_arg_1020() {
        let results = run_mini(
            "Name: eduvpn-client\n%package -n python-%{name}\nSummary: s\n%files %{python_files %{name}}\n",
        );
        assert!(
            lines_for(&results, "subpackage-without-files").is_empty(),
            "{results:?}"
        );
    }

    #[test]
    fn subpackage_quoted_files_name_1020() {
        let results = run_mini(
            "Name: libxdg-basedir\n%define soname 1\n%package -n %{name}%{soname}\nSummary: s\n%files -n \"%{name}%{soname}\"\n/usr/lib/libxdg-basedir.so.1\n",
        );
        assert!(
            lines_for(&results, "subpackage-without-files").is_empty(),
            "{results:?}"
        );
    }

    #[test]
    fn subpackage_python_files_no_arg_covers_python_only_1020() {
        // The no-argument generation form covers the declared
        // python subpackages; an unrelated header still fires.
        let results = run_mini(
            "Name: mapserver\n%package -n python-mapscript\nSummary: s\n%package tools\nSummary: t\n%files %python_files\n",
        );
        let lines = lines_for(&results, "subpackage-without-files");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("%package tools"), "{lines:?}");
    }

    #[test]
    fn subpackage_undecidable_shapes_stay_quiet_1020() {
        // Unresolved macro in the %package header.
        let results = run_mini("Name: foo\n%package %{unknownmacro}\nSummary: u\n");
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
        // A spec using %include.
        let results =
            run_mini("Name: foo\n%include %{_sourcedir}/x.inc\n%package libs\nSummary: l\n");
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
        // A lookalike directive is no `%include`: it does not
        // make coverage undecidable.
        let results = run_mini("Name: foo\n%includefoo x.inc\n%package libs\nSummary: l\n");
        assert!(
            has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
        // The KMP template under %kernel_module_package.
        let results = run_mini(
            "Name: foo\n%kernel_module_package -n foo\n%package -n foo-kmp-default\nSummary: k\n",
        );
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn subpackage_files_header_after_shell_traps_1020() {
        // Shell state opened in an earlier section does not hide a
        // later %files header from the scan.
        let results = run_mini(
            "Name: foo\n%package doc\nSummary: d\n%description doc\nd\n%prep\necho $((1<<n))\nprintf $'it\\'s\\n'\ncat <<\\EOF\nbody\nEOF\n%files doc\n",
        );
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn comment_in_continued_command_fires_1020() {
        let results = run_mini("Name: foo\n%prep\n./configure \\\n# comment\n--flags\n");
        let lines = lines_for(&results, "comment-in-continued-command");
        assert_eq!(lines.len(), 1, "{results:?}");
        // The ardour shape: comment inside the chain under %ifarch.
        let results = run_mini(
            "Name: foo\n%prep\n%ifarch aarch64\n./waf configure \\\n# comment\n--dist-target=aarch64\n%endif\n",
        );
        assert_eq!(
            lines_for(&results, "comment-in-continued-command").len(),
            1,
            "{results:?}"
        );
        // Assignment continued into a comment.
        let results = run_mini("Name: foo\n%prep\nFOO=bar \\\n# comment\n./configure\n");
        assert_eq!(
            lines_for(&results, "comment-in-continued-command").len(),
            1,
            "{results:?}"
        );
        // A commented-out flag that keeps its backslash still fires:
        // the comment itself is the line that ends the command.
        let results = run_mini("Name: foo\n%prep\n./configure \\\n# --foo \\\n--bar\n");
        assert_eq!(
            lines_for(&results, "comment-in-continued-command").len(),
            1,
            "{results:?}"
        );
    }

    #[test]
    fn comment_in_continued_command_quiet_shapes_1020() {
        // %else restores the pre-%if continuation state.
        let results = run_mini("Name: foo\n%prep\n%if 1\ncmd \\\n%else\n# c\n%endif\n");
        assert!(
            !has(&results, "comment-in-continued-command"),
            "unexpected: {results:?}"
        );
        // A `#` line inside a macro body.
        let results = run_mini("Name: foo\n%define foo \\\n# text\nbar\n%prep\ncmd \\\n# c\n");
        assert_eq!(
            lines_for(&results, "comment-in-continued-command").len(),
            1,
            "{results:?}"
        );
        let results = run_mini("Name: foo\n%define foo \\\n# text\nbar\n%prep\ncmd\n# c\n");
        assert!(
            !has(&results, "comment-in-continued-command"),
            "unexpected: {results:?}"
        );
        // A `#` line inside a heredoc body.
        let results = run_mini("Name: foo\n%prep\ncat <<EOF\n# text\nEOF\n");
        assert!(
            !has(&results, "comment-in-continued-command"),
            "unexpected: {results:?}"
        );
        // A `#` line inside a multi-line quoted string.
        let results = run_mini("Name: foo\n%prep\necho 'one\n# two'\n");
        assert!(
            !has(&results, "comment-in-continued-command"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn silent_constructs_gap_fixes_1164() {
        // Item 1: the `for` credit reads the last shell word before
        // the variable, whatever precedes it on the line.
        let results =
            run_mini("Name: foo\n%prep\nif true; then for name in a; do echo ${name}; done; fi\n");
        assert!(
            !has(&results, "spec-tag-as-shell-variable"),
            "unexpected: {results:?}"
        );
        // Item 6: `while read` credits the loop variable.
        let results =
            run_mini("Name: foo\n%prep\nwhile read name; do echo $name; done < /dev/null\n");
        assert!(
            !has(&results, "spec-tag-as-shell-variable"),
            "unexpected: {results:?}"
        );
        // Item 9: `echo name=...` is not an assignment; `name+=...`
        // at command position is.
        let results = run_mini("Name: foo\n%prep\necho name=text\necho $name\n");
        assert_eq!(
            lines_for(&results, "spec-tag-as-shell-variable").len(),
            1,
            "{results:?}"
        );
        let results = run_mini("Name: foo\n%prep\nname+=x\necho $name\n");
        assert!(
            !has(&results, "spec-tag-as-shell-variable"),
            "unexpected: {results:?}"
        );
        // Item 14: `${#name}` and `${!name}` read the tag variables.
        let results = run_mini("Name: foo\n%prep\necho ${#name} ${!version}\n");
        assert_eq!(
            lines_for(&results, "spec-tag-as-shell-variable").len(),
            2,
            "{results:?}"
        );
        // Item 3: the full conditional family saves and restores the
        // continuation state.
        let results = run_mini("Name: foo\n%prep\n%ifdef %{x}\ncmd \\\n%else\n# c\n%endif\n");
        assert!(
            !has(&results, "comment-in-continued-command"),
            "unexpected: {results:?}"
        );
        let results =
            run_mini("Name: foo\n%prep\n%ifarch x86_64\ncmd \\\n%elifarch aarch64\n# c\n%endif\n");
        assert!(
            !has(&results, "comment-in-continued-command"),
            "unexpected: {results:?}"
        );
        // Item 7: a backslash followed by a blank is an escaped
        // blank, not a continuation.
        let results = run_mini("Name: foo\n%prep\ncmd \\ \n# c\n");
        assert!(
            !has(&results, "comment-in-continued-command"),
            "unexpected: {results:?}"
        );
        // Item 15: a backslash-terminated comment keeps the
        // continuation state, so the next comment line is still
        // inside the continued command.
        let results = run_mini("Name: foo\n%prep\ncmd \\\n# c \\\n# d\n");
        assert_eq!(
            lines_for(&results, "comment-in-continued-command").len(),
            2,
            "{results:?}"
        );
        // Item 11: a shift inside arithmetic nested in a subshell is
        // not a heredoc; the comment after the continued line fires.
        let results = run_mini("Name: foo\n%prep\n( echo $(( (1 << 2) )) ) \\\n# comment\n");
        assert_eq!(
            lines_for(&results, "comment-in-continued-command").len(),
            1,
            "{results:?}"
        );
    }

    #[test]
    fn silent_constructs_heredoc_terminator_1164() {
        // Item 10: a plain heredoc terminator is the exact line; a
        // blank-padded line does not end a quoted heredoc.
        let results = run_mini("Name: foo\n%prep\ncat <<'EOF'\nbody\n EOF\necho $name\nEOF\n");
        assert!(
            !has(&results, "spec-tag-as-shell-variable"),
            "unexpected: {results:?}"
        );
        // The `<<-` form strips leading tabs, and only tabs.
        let results = run_mini("Name: foo\n%prep\ncat <<-EOF\nbody\n\tEOF\necho $name\n");
        assert_eq!(
            lines_for(&results, "spec-tag-as-shell-variable").len(),
            1,
            "{results:?}"
        );
        let results = run_mini("Name: foo\n%prep\ncat <<-'EOF'\nbody\n  EOF\necho $name\nEOF\n");
        assert!(
            !has(&results, "spec-tag-as-shell-variable"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn silent_constructs_macro_body_and_undefine_1164() {
        // Item 2: a header-shaped line inside a macro body is body
        // text, not a %package header.
        let results =
            run_mini("Name: foo\n%define x \\\n%package evil\n%prep\ntrue\n%files\n/usr/bin/foo\n");
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
        // Item 4: `%undefine` removes a collected define, so the
        // subpackage name built from it is undecidable and skipped;
        // without the undefine the same shape fires.
        let results = run_mini(
            "Name: foo\n%define suffix bar\n%package %{suffix}\nSummary: s\n%description %{suffix}\nd\n%files baz\n/usr/bin/x\n",
        );
        assert_eq!(
            lines_for(&results, "subpackage-without-files").len(),
            1,
            "{results:?}"
        );
        let results = run_mini(
            "Name: foo\n%define suffix bar\n%undefine suffix\n%package %{suffix}\nSummary: s\n%description %{suffix}\nd\n%files baz\n/usr/bin/x\n",
        );
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn silent_constructs_name_conflict_and_python_family_1164() {
        // Item 12: conflicting Name: headers make the base name
        // undecidable; an identical duplicate does not.
        let results = run_mini(
            "Name: foo\nName: bar\n%package sub\nSummary: s\n%description sub\nd\n%files\n/usr/bin/foo\n",
        );
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
        let results = run_mini(
            "Name: foo\nName: foo\n%package sub\nSummary: s\n%description sub\nd\n%files\n/usr/bin/foo\n",
        );
        assert_eq!(
            lines_for(&results, "subpackage-without-files").len(),
            1,
            "{results:?}"
        );
        // Item 5: the no-arg %{python_files} credit covers the
        // python-digit flavour family, not just python-/python3-.
        let results = run_mini(
            "Name: python-foo\n%package -n python311-bar\nSummary: s\n%description -n python311-bar\nd\n%files %{python_files}\n",
        );
        assert!(
            !has(&results, "subpackage-without-files"),
            "unexpected: {results:?}"
        );
        let results = run_mini(
            "Name: python-foo\n%package -n ruby-bar\nSummary: s\n%description -n ruby-bar\nd\n%files %{python_files}\n",
        );
        assert_eq!(
            lines_for(&results, "subpackage-without-files").len(),
            1,
            "{results:?}"
        );
    }

    #[test]
    fn silent_constructs_scriptlet_interpreter_1164() {
        // Item 13: a scriptlet whose -p interpreter is not a shell
        // is not shell-scanned; a shell interpreter still is.
        let results = run_mini("Name: foo\n%post -p /usr/bin/python3\nprint($name)\n");
        assert!(
            !has(&results, "spec-tag-as-shell-variable"),
            "unexpected: {results:?}"
        );
        let results = run_mini("Name: foo\n%post -p /bin/sh\necho $name\n");
        assert_eq!(
            lines_for(&results, "spec-tag-as-shell-variable").len(),
            1,
            "{results:?}"
        );
    }

    #[test]
    fn sc_expand_placeholder_and_utf8_1164() {
        // Items 8 and 16: the %% placeholder never leaks into an
        // expansion result, and non-ASCII text survives expansion.
        let check = SpecCheck::new(&config_mini());
        assert_eq!(check.sc_expand("foo%%bar"), Some("foo%bar".to_string()));
        assert_eq!(check.sc_expand("100%%"), Some("100%".to_string()));
        assert_eq!(check.sc_expand("föö%{nil}"), Some("föö".to_string()));
    }

    #[test]
    fn spec_tag_as_shell_variable_fires_1020() {
        let results = run_mini("Name: foo\n%prep\nrm -rf %{buildroot}/doc/${name}\n");
        let lines = lines_for(&results, "spec-tag-as-shell-variable");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("${name}"), "{lines:?}");
        assert!(lines[0].contains("$RPM_PACKAGE_NAME"), "{lines:?}");
        // The zsh shape, in %build.
        let results = run_mini(
            "Name: zsh\n%build\n./configure --enable-fndir=/usr/share/%{name}/${version}/functions\n",
        );
        let lines = lines_for(&results, "spec-tag-as-shell-variable");
        assert_eq!(lines.len(), 1, "{results:?}");
        // Inside double quotes the variable still expands.
        let results = run_mini("Name: foo\n%prep\necho \"$release\"\n");
        assert_eq!(
            lines_for(&results, "spec-tag-as-shell-variable").len(),
            1,
            "{results:?}"
        );
    }

    #[test]
    fn spec_tag_as_shell_variable_scriptlet_message_1020() {
        // Install-time scriptlets name only the rpm macro: rpm exports
        // no RPM_PACKAGE_* variables there.
        let results = run_mini("Name: foo\n%post\necho $version\n");
        let lines = lines_for(&results, "spec-tag-as-shell-variable");
        assert_eq!(lines.len(), 1, "{results:?}");
        assert!(lines[0].contains("%{version}"), "{lines:?}");
        assert!(!lines[0].contains("RPM_PACKAGE"), "{lines:?}");
    }

    #[test]
    fn tag_var_line_numbers_stay_absolute_1020() {
        // Findings flushed at a later section header keep the absolute
        // line of the use, and flushing must not disturb the line
        // counter for the sections that follow.
        let spec =
            "Name: foo\n%post a\necho ${name}\n%postun a\necho ${name}\n%post b\necho ${name}\n";
        let results = run_mini(spec);
        let hits = lines_for(&results, "spec-tag-as-shell-variable");
        assert_eq!(hits.len(), 3, "{results:?}");
        assert!(hits[0].contains(":3:"), "{hits:?}");
        assert!(hits[1].contains(":5:"), "{hits:?}");
        assert!(hits[2].contains(":7:"), "{hits:?}");
    }

    #[test]
    fn tag_var_heredoc_closes_and_assignments_count_1020() {
        // The heredoc terminator ends the body: lines after it are
        // shell again, and an assignment there counts for the
        // section (as does one anywhere else in the section).
        let results =
            run_mini("Name: foo\n%build\ncat <<EOF\nbody\nEOF\nname=${nic%%:*}\necho ${name}\n");
        assert!(
            lines_for(&results, "spec-tag-as-shell-variable").is_empty(),
            "{results:?}"
        );
        let results =
            run_mini("Name: foo\n%build\ncat <<EOF\necho $name\nEOF\nname=x\necho $name\n");
        assert!(
            lines_for(&results, "spec-tag-as-shell-variable").is_empty(),
            "{results:?}"
        );
    }

    #[test]
    fn quoted_heredoc_keeps_quote_state_1020() {
        // A quoted heredoc delimiter does not open a quote: lines
        // after the terminator scan as plain shell, so a tag
        // variable there still fires and continuation tracking
        // still works, while a single-quoted variable stays quiet.
        for opener in ["cat <<'EOF'", "cat <<\"EOF\""] {
            let spec = format!("Name: foo\n%prep\n{opener}\nbody\nEOF\necho $name\n");
            let results = run_mini(&spec);
            assert_eq!(
                lines_for(&results, "spec-tag-as-shell-variable").len(),
                1,
                "opener {opener}: {results:?}"
            );
            let spec = format!(
                "Name: foo\n%prep\n{opener}\nbody\nEOF\n./configure \\\n# comment\n--flags\n"
            );
            let results = run_mini(&spec);
            assert_eq!(
                lines_for(&results, "comment-in-continued-command").len(),
                1,
                "opener {opener}: {results:?}"
            );
            let spec = format!("Name: foo\n%prep\n{opener}\nbody\nEOF\necho '$name'\n");
            let results = run_mini(&spec);
            assert!(
                !has(&results, "spec-tag-as-shell-variable"),
                "opener {opener}: {results:?}"
            );
        }
    }

    #[test]
    fn tag_var_env_prefixed_read_assigns_1020() {
        let results =
            run_mini("Name: foo\n%build\nIFS=: read -r name vid did <<< \"$nic\"\necho ${name}\n");
        assert!(
            lines_for(&results, "spec-tag-as-shell-variable").is_empty(),
            "{results:?}"
        );
    }

    #[test]
    fn spec_tag_as_shell_variable_quiet_shapes_1020() {
        for text in [
            "Name: foo\n%prep\necho %{name}\n",
            "Name: foo\n%prep\necho $RPM_PACKAGE_NAME\n",
            "Name: foo\n%prep\necho $NAME\n",
            "Name: foo\n%prep\necho \\$name\n",
            "Name: foo\n%prep\nawk '{print $name}' file\n",
            "Name: foo\n%prep\ncat <<'EOF'\n$name\nEOF\n",
            "Name: foo\n%prep\ncat <<\\EOF\n$name\nEOF\n",
            "Name: foo\n%prep\nname=foo\necho $name\n",
            "Name: foo\n%prep\necho $name\nname=foo\n",
            "Name: foo\n%prep\nfor name in a b; do echo $name; done\n",
            "Name: foo\n%prep\nread name\necho $name\n",
            "Name: foo\n%prep\nlocal name\necho $name\n",
        ] {
            let results = run_mini(text);
            assert!(
                !has(&results, "spec-tag-as-shell-variable"),
                "spec: {text:?} unexpected: {results:?}"
            );
        }
    }

    #[test]
    fn check_source_tolerates_an_unreadable_payload_spec() {
        // A payload spec listed in the SRPM that cannot be opened
        // — removed between the listing and the read — is
        // judged on the header name alone and the spec checks are
        // skipped for it, without panicking.
        let missing = |name: &str| crate::pkg::pkgfile::PkgFile {
            name: name.to_string(),
            path: format!("/nonexistent/{name}"),
            ..Default::default()
        };
        let quiet = run_source(vec![missing("w6-tmpfiles.spec")]);
        assert!(quiet.is_empty(), "results: {quiet:?}");
        let firing = run_source(vec![missing("stray.spec")]);
        assert_eq!(
            lines_for(&firing, "invalid-spec-name").len(),
            1,
            "results: {firing:?}"
        );
    }

    #[test]
    fn check_source_runs_spec_checks_on_the_header_named_spec() {
        // With several payload specs, the spec checks run on the
        // header-named file in preference to an earlier
        // declaration-named one: the header name is the container's
        // own name for the source.
        let dir = tempfile::tempdir().unwrap();
        let declared = source_spec(
            &dir,
            "alpha.spec",
            "Name: alpha\nVersion: 1\n%clean\nrm -rf %{buildroot}\n",
        );
        let header = source_spec(&dir, "w6-tmpfiles.spec", "Name: renamed\nVersion: 1\n");
        let results = run_source(vec![declared, header]);
        assert!(
            !has(&results, "superfluous-%clean-section"),
            "results: {results:?}"
        );
        let lines = lines_for(&results, "no-%prep-section");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("w6-tmpfiles.spec"), "line: {}", lines[0]);
    }

    #[test]
    fn check_source_unreadable_header_named_spec_falls_back_to_a_declared_one() {
        // The header-named payload file cannot be opened — it vanished
        // between the SRPM listing and the read — while a later
        // declaration-named file is readable: the spec checks run on
        // the readable declaration-named file.
        let missing_header = crate::pkg::pkgfile::PkgFile {
            name: "w6-tmpfiles.spec".to_string(),
            path: "/nonexistent/w6-tmpfiles.spec".to_string(),
            ..Default::default()
        };
        let dir = tempfile::tempdir().unwrap();
        let declared = source_spec(
            &dir,
            "alpha.spec",
            "Name: alpha\nVersion: 1\n%clean\nrm -rf %{buildroot}\n",
        );
        let results = run_source(vec![missing_header, declared]);
        assert!(!has(&results, "invalid-spec-name"), "results: {results:?}");
        let lines = lines_for(&results, "superfluous-%clean-section");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("alpha.spec"), "line: {}", lines[0]);
    }

    #[test]
    fn check_source_fallback_uses_the_last_readable_spec() {
        // No payload spec is consistent and the last one cannot be
        // opened: the spec checks run on the last readable file.
        let dir = tempfile::tempdir().unwrap();
        let readable = source_spec(
            &dir,
            "one.spec",
            "Name: uno\nVersion: 1\n%clean\nrm -rf %{buildroot}\n",
        );
        let missing_last = crate::pkg::pkgfile::PkgFile {
            name: "dos.spec".to_string(),
            path: "/nonexistent/dos.spec".to_string(),
            ..Default::default()
        };
        let results = run_source(vec![readable, missing_last]);
        assert_eq!(
            lines_for(&results, "invalid-spec-name").len(),
            1,
            "results: {results:?}"
        );
        let lines = lines_for(&results, "superfluous-%clean-section");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("one.spec"), "line: {}", lines[0]);
    }

    #[test]
    fn check_source_runs_spec_checks_on_the_last_spec_when_none_is_consistent() {
        // No payload spec matches the header name or its own
        // declarations: the finding fires and the spec checks run
        // on the last file.
        let dir = tempfile::tempdir().unwrap();
        let first = source_spec(&dir, "one.spec", "Name: uno\nVersion: 1\n");
        let last = source_spec(
            &dir,
            "dos.spec",
            "Name: deux\nVersion: 1\n%clean\nrm -rf %{buildroot}\n",
        );
        let results = run_source(vec![first, last]);
        assert_eq!(
            lines_for(&results, "invalid-spec-name").len(),
            1,
            "results: {results:?}"
        );
        let lines = lines_for(&results, "superfluous-%clean-section");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("dos.spec"), "line: {}", lines[0]);
    }

    /// Write a payload file's bytes into `dir` and return its `PkgFile`,
    /// for `check_source` Qt tests (archive fixtures).
    fn source_bytes(
        dir: &tempfile::TempDir,
        name: &str,
        bytes: &[u8],
    ) -> crate::pkg::pkgfile::PkgFile {
        let path = dir.path().join(name);
        std::fs::write(&path, bytes).unwrap();
        crate::pkg::pkgfile::PkgFile {
            name: name.to_string(),
            path: path.to_string_lossy().to_string(),
            ..Default::default()
        }
    }

    /// A minimal ustar archive holding one regular file, for Qt archive
    /// tests: a 512-byte header (name, octal size, `ustar` magic), the
    /// data padded to 512, and the end-of-archive zero blocks.
    fn ustar_single(name: &str, data: &[u8]) -> Vec<u8> {
        ustar_members(&[(name, data)])
    }

    /// A minimal ustar archive holding several regular files, for Qt
    /// archive tests: each member is a 512-byte header plus its data
    /// padded to 512, then the end-of-archive zero blocks.
    fn ustar_members(members: &[(&str, &[u8])]) -> Vec<u8> {
        let mut out = Vec::new();
        for (name, data) in members {
            let mut header = [0u8; 512];
            let name_bytes = name.as_bytes();
            header[..name_bytes.len()].copy_from_slice(name_bytes);
            let size = format!("{:011o}\0", data.len());
            header[124..136].copy_from_slice(size.as_bytes());
            header[156] = b'0';
            header[257..262].copy_from_slice(b"ustar");
            let mut checksum = 0u32;
            for (i, b) in header.iter().enumerate() {
                checksum += if (148..156).contains(&i) {
                    b' ' as u32
                } else {
                    *b as u32
                };
            }
            let checksum_field = format!("{:06o}\0 ", checksum);
            header[148..156].copy_from_slice(checksum_field.as_bytes());
            out.extend_from_slice(&header);
            out.extend_from_slice(data);
            out.resize(out.len() + (512 - data.len() % 512) % 512, 0);
        }
        out.extend_from_slice(&[0u8; 1024]);
        out
    }

    /// Gzip a byte slice, for Qt archive tests.
    fn gzip_bytes(data: &[u8]) -> Vec<u8> {
        use std::io::Write;
        let mut encoder = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::default());
        encoder.write_all(data).unwrap();
        encoder.finish().unwrap()
    }

    /// A zip archive holding deflated files, with each entry's
    /// declared uncompressed size set to its `declared` value in both
    /// the local and the central-directory headers (the CRC stays the
    /// CRC of the actual content). For Qt zip-walk tests with lying
    /// headers.
    fn zip_lying_entries(entries: &[(&str, &[u8], u64)]) -> Vec<u8> {
        use std::io::Write;
        let mut out = Vec::new();
        {
            let mut writer = zip::ZipWriter::new(std::io::Cursor::new(&mut out));
            for (name, data, _) in entries {
                let options = zip::write::SimpleFileOptions::default()
                    .compression_method(zip::CompressionMethod::Deflated);
                writer.start_file(name, options).unwrap();
                writer.write_all(data).unwrap();
            }
            writer.finish().unwrap();
        }
        // Patch the uncompressed-size fields in file order: local
        // headers (+22), then central-directory headers (+24). The
        // headers are found by walking the archive structurally, so
        // a `PK` byte sequence inside entry data is never mistaken
        // for a header.
        let mut pos = 0;
        for (_, _, declared) in entries {
            assert!(
                out[pos..].starts_with(b"PK\x03\x04"),
                "local header at {pos}"
            );
            let compressed =
                u32::from_le_bytes(out[pos + 18..pos + 22].try_into().unwrap()) as usize;
            let name_len = u16::from_le_bytes(out[pos + 26..pos + 28].try_into().unwrap()) as usize;
            let extra_len =
                u16::from_le_bytes(out[pos + 28..pos + 30].try_into().unwrap()) as usize;
            let has_descriptor = out[pos + 6] & 0x08 != 0;
            out[pos + 22..pos + 26].copy_from_slice(&(*declared as u32).to_le_bytes());
            pos += 30 + name_len + extra_len + compressed;
            // A data descriptor follows the data when flag bit 3 is
            // set (12 bytes, 16 with its `PK\x07\x08` signature).
            if has_descriptor {
                pos += if out[pos..].starts_with(b"PK\x07\x08") {
                    16
                } else {
                    12
                };
            }
        }
        for (_, _, declared) in entries {
            assert!(
                out[pos..].starts_with(b"PK\x01\x02"),
                "central directory at {pos}"
            );
            let name_len = u16::from_le_bytes(out[pos + 28..pos + 30].try_into().unwrap()) as usize;
            let extra_len =
                u16::from_le_bytes(out[pos + 30..pos + 32].try_into().unwrap()) as usize;
            let comment_len =
                u16::from_le_bytes(out[pos + 32..pos + 34].try_into().unwrap()) as usize;
            out[pos + 24..pos + 28].copy_from_slice(&(*declared as u32).to_le_bytes());
            pos += 46 + name_len + extra_len + comment_len;
        }
        out
    }

    #[test]
    fn qtsql_driver_without_requires_fires_1659() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto db = QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: qtsql-driver-without-requires"),
            "line: {}",
            lines[0]
        );
        assert!(lines[0].contains("QSQLITE"), "line: {}", lines[0]);
        assert!(lines[0].contains("qt6-sql-sqlite"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_driver_with_requires_is_quiet_1659() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qtsql.spec",
            "Name: qtsql\nVersion: 1\nRequires: qt6-sql-sqlite >= 6.0\n",
        );
        let src = source_spec(
            &dir,
            "db.cpp",
            "QSqlDatabase::addDatabase(QStringLiteral(\"QSQLITE\"));\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_unknown_driver_is_quiet_1659() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(&dir, "db.cpp", "QSqlDatabase::addDatabase(\"QIBASE\");\n");
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_driver_in_comment_is_quiet_1659() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "// QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_driver_in_block_comment_is_quiet_1659() {
        // A `/* */` comment hides the call, whether it spans lines or
        // not, and code after the comment still fires.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "/* QSqlDatabase::addDatabase(\"QSQLITE\"); */\n/*\nQSqlDatabase::addDatabase(\"QPSQL\");\n*/\nQSqlDatabase::addDatabase(\"QMYSQL\");\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QMYSQL"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_driver_wrapped_call_fires_1659() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto db = QSqlDatabase::addDatabase(\n    QStringLiteral(\n        \"QSQLITE\"));\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QSQLITE"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_url_string_does_not_hide_call_1659() {
        // A `//` inside a string literal is not a comment start, so
        // the call after it still fires.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto url = \"http://example.com\";\nQSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QSQLITE"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_raw_string_quote_does_not_hide_comment_1659() {
        // A quote inside a C++ raw string never opens a string
        // literal, so a commented-out call on the same line after
        // it stays quiet.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto s = R\"sql(a\"b)sql\"; // QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_call_after_raw_string_fires_1659() {
        // A live call after a raw string still fires.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto s = R\"(a\"b)\";\nQSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QSQLITE"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_driver_in_raw_string_is_quiet_1659() {
        // Literal call text inside a raw string is data, not a live
        // call: the raw string's contents are blanked before grepping.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto s = R\"(db.addDatabase(\"QSQLITE\");)\";\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_odbc_driver_without_requires_fires_1659() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto db = QSqlDatabase::addDatabase(\"QODBC\");\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QODBC"), "line: {}", lines[0]);
        assert!(lines[0].contains("qt6-sql-unixODBC"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_driver_in_patch_is_quiet_1659() {
        // A patch or diff carries diff hunks, not source text: a
        // firing call inside one stays quiet.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let patch = source_spec(
            &dir,
            "fix.patch",
            "--- a/db.cpp\n+++ b/db.cpp\n+QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let diff = source_spec(
            &dir,
            "fix.diff",
            "--- a/db.cpp\n+++ b/db.cpp\n+QSqlDatabase::addDatabase(\"QPSQL\");\n",
        );
        let results = run_source(vec![spec, patch, diff]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_driver_in_nested_tarball_fires_1659() {
        // One archive inside the top-level archive is still walked.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let inner = ustar_single("db.cpp", b"QSqlDatabase::addDatabase(\"QPSQL\");\n");
        let outer = ustar_single("inner.tar.gz", &gzip_bytes(&inner));
        let archive = source_bytes(&dir, "qtsql-1.0.tar.gz", &gzip_bytes(&outer));
        let results = run_source(vec![spec, archive]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QPSQL"), "line: {}", lines[0]);
        assert!(
            lines[0].contains("qt6-sql-postgresql"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qtsql_driver_in_doubly_nested_tarball_is_quiet_1659() {
        // The nesting cap is one level: an archive inside an archive
        // inside the top-level archive is never walked, so a driver
        // call in a depth-2 member stays quiet.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let deepest = ustar_single("db.cpp", b"QSqlDatabase::addDatabase(\"QPSQL\");\n");
        let middle = ustar_single("deep.tar.gz", &gzip_bytes(&deepest));
        let inner = ustar_single("mid.tar.gz", &gzip_bytes(&middle));
        let archive = source_bytes(&dir, "qtsql-1.0.tar.gz", &gzip_bytes(&inner));
        let results = run_source(vec![spec, archive]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_driver_in_zip_with_large_declared_size_fires_1659() {
        // A large-declared/small-actual entry is not skipped on its
        // header claim when it hides a valid driver call; the walk
        // follows the capped read.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let driver = b"QSqlDatabase::addDatabase(\"QPSQL\");\n";
        let zip = zip_lying_entries(&[(
            "db.cpp",
            driver as &[u8],
            prebuilt::MAX_ENTRY_BYTES as u64 + 1,
        )]);
        let archive = source_bytes(&dir, "qtsql-1.0.zip", &zip);
        let results = run_source(vec![spec, archive]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QPSQL"), "line: {}", lines[0]);
        assert!(
            lines[0].contains("qt6-sql-postgresql"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qt_walk_zip_charges_actual_bytes_1659() {
        // Small-declared/large-actual entries are charged on what was
        // actually read, not their header claim: five of them must not
        // exhaust a 40-byte budget before the real entry is reached
        // (nothing is charged: the read fails on
        // the size limit), so the driver call is still found. The
        // declared size is 0, so the pin does not depend on the
        // reader's first-probe size: the read fails before any byte
        // lands whatever the probe.
        let driver = b"QSqlDatabase::addDatabase(\"QPSQL\");\n";
        let lying_data = [b'A'; 1000];
        let lying_names: Vec<String> = (0..5).map(|i| format!("lying{i}.cpp")).collect();
        let mut entries: Vec<(&str, &[u8], u64)> = lying_names
            .iter()
            .map(|name| (name.as_str(), &lying_data[..], 0))
            .collect();
        entries.push(("db.cpp", driver as &[u8], driver.len() as u64));
        let zip = zip_lying_entries(&entries);
        let mut archive = zip::ZipArchive::new(std::io::Cursor::new(zip)).unwrap();
        let mut state = QtWalkState {
            evidence: QtSourceEvidence::default(),
            budget_left: 40,
        };
        qt_walk_zip(&mut archive, 0, &mut state);
        assert!(
            state.evidence.drivers.contains("QPSQL"),
            "drivers: {:?}",
            state.evidence.drivers
        );
    }

    #[test]
    fn qml_own_uri_via_files_bare_dir_is_quiet_1690() {
        // A `%files` directory entry without a trailing slash names
        // the module itself: the old capture recorded its
        // parent instead.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\n%description\nFoo\n%files\n%{_qt6_qmldir}/org/kde/foo\n",
        );
        let src = source_spec(&dir, "main.qml", "import org.kde.foo 1.0\n");
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qml-import-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qml_own_uri_via_files_bare_dir_parent_fires_1690() {
        // The parent of a bare directory entry is not the package's
        // own module: an import of it still fires.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\n%description\nFoo\n%files\n%{_qt6_qmldir}/org/kde/foo\n",
        );
        let src = source_spec(&dir, "main.qml", "import org.kde 1.0\n");
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qml-import-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("qt6qmlimport(org.kde)"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qml_own_uri_via_files_bare_spellings_are_quiet_1690() {
        // The `%_qt6_qmldir`-bare and `%{_libdir}/qt6/qml`
        // spellings name the module too.
        for spelling in [
            "%_qt6_qmldir/org/kde/foo/",
            "%{_libdir}/qt6/qml/org/kde/foo/",
        ] {
            let dir = tempfile::tempdir().unwrap();
            let spec = source_spec(
                &dir,
                "qmlfoo.spec",
                &format!("Name: qmlfoo\nVersion: 1\n%description\nFoo\n%files\n{spelling}\n"),
            );
            let src = source_spec(&dir, "main.qml", "import org.kde.foo 1.0\n");
            let results = run_source(vec![spec, src]);
            assert!(
                !has(&results, "qml-import-without-requires"),
                "spelling {spelling}: {results:?}"
            );
        }
    }

    #[test]
    fn qml_own_uri_via_files_comment_fires_1690() {
        // A commented `%files` line names no module.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\n%description\nFoo\n%files\n# %{_qt6_qmldir}/org/kde/foo/\n",
        );
        let src = source_spec(&dir, "main.qml", "import org.kde.foo 1.0\n");
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qml-import-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("qt6qmlimport(org.kde.foo)"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qml_own_uri_via_files_glob_fires_1690() {
        // A glob-truncated `%files` path names no module:
        // the old capture recorded its parent instead.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\n%description\nFoo\n%files\n%{_qt6_qmldir}/org/kde/*\n",
        );
        let src = source_spec(&dir, "main.qml", "import org.kde 1.0\n");
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qml-import-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("qt6qmlimport(org.kde)"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qml_own_uri_via_files_macro_truncated_fires_1690() {
        // A macro-truncated `%files` path names no module:
        // the old capture recorded its parent instead.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\n%description\nFoo\n%files\n%{_qt6_qmldir}/org/kde/foo%{?_isa}\n",
        );
        let src = source_spec(&dir, "main.qml", "import org.kde 1.0\n");
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qml-import-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("qt6qmlimport(org.kde)"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qml_own_uri_via_files_macro_truncated_module_fires_1690() {
        // A macro-truncated `%files` path names no module:
        // the `%` arm of the glob/macro rejection is what keeps the
        // truncated module itself out — importing the truncated
        // module must still fire, not just its parent.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\n%description\nFoo\n%files\n%{_qt6_qmldir}/org/kde/foo%{?_isa}\n",
        );
        let src = source_spec(&dir, "main.qml", "import org.kde.foo 1.0\n");
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qml-import-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("qt6qmlimport(org.kde.foo)"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qtsql_adddatabase_substring_is_quiet_1690() {
        // No left word boundary: `myaddDatabase` / `foo_addDatabase`
        // substring-match the old pattern.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "db.cpp",
            "myaddDatabase(\"QSQLITE\");\nfoo_addDatabase(\"QPSQL\");\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_driver_in_module_sources_fires_1690() {
        // The extension allowlist missed `.c++` / `.h++` / `.cppm` /
        // `.ixx` / `.mpp`: a driver call in one of those
        // files stayed quiet.
        for name in ["db.c++", "db.h++", "db.cppm", "db.ixx", "db.mpp"] {
            let dir = tempfile::tempdir().unwrap();
            let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
            let src = source_spec(
                &dir,
                name,
                "auto db = QSqlDatabase::addDatabase(\"QSQLITE\");\n",
            );
            let results = run_source(vec![spec, src]);
            let lines = lines_for(&results, "qtsql-driver-without-requires");
            assert_eq!(lines.len(), 1, "file {name}: {results:?}");
            assert!(lines[0].contains("QSQLITE"), "line: {}", lines[0]);
        }
    }

    #[test]
    fn raw_string_end_bounded_scan_1690() {
        // An unterminated raw string longer than the cap is not a
        // raw string: the closing search stops at the cap
        // instead of scanning to the end of the member. The failed
        // search spends the cap (plus the one byte past it) from
        // the per-member budget; a successful search spends
        // nothing.
        let mut spent = 0usize;
        let mut over = b"R\"(x".to_vec();
        over.extend(std::iter::repeat_n(b'a', QT_RAW_STRING_MAX_BYTES + 1));
        over.extend_from_slice(b")\"");
        assert_eq!(raw_string_end(&over, 1, &mut spent), None);
        assert_eq!(spent, QT_RAW_STRING_MAX_BYTES + 1);
        let mut under = b"R\"(x".to_vec();
        under.extend(std::iter::repeat_n(b'a', QT_RAW_STRING_MAX_BYTES - 1));
        under.extend_from_slice(b")\"");
        assert_eq!(raw_string_end(&under, 1, &mut spent), Some(under.len() - 1));
        assert_eq!(spent, QT_RAW_STRING_MAX_BYTES + 1);
        // An exhausted budget refuses even a well-formed raw string:
        // the search stops at once instead of scanning.
        let mut exhausted = QT_RAW_STRING_TOTAL_BUDGET;
        assert_eq!(raw_string_end(&under, 1, &mut exhausted), None);
    }

    #[test]
    fn qtsql_packed_unterminated_raw_strings_terminate_1690() {
        // A member densely packed with unterminated `R"X(` must
        // terminate within the per-member scan budget:
        // once the budget is spent the stripper stops attempting
        // raw-string detection, so a later genuine raw string is
        // treated as an ordinary string and the driver call inside
        // it fires alongside the real call. Without the budget the
        // packed scans alone cost O(occurrences x cap) — and the
        // genuine raw string would be blanked, leaving one finding.
        // The packed openings use delimiter `X` so their closing
        // search cannot succeed on the genuine string's `)"`.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let mut text = String::new();
        for _ in 0..1000 {
            text.push_str("R\"X(");
            text.push_str(&"a".repeat(100));
            text.push_str("\" ");
        }
        text.push_str("auto s = R\"(QSqlDatabase::addDatabase(\"QSQLITE\");)\";\n");
        text.push_str("QSqlDatabase::addDatabase(\"QPSQL\");\n");
        let src = source_spec(&dir, "db.cpp", &text);
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 2, "results: {results:?}");
        assert!(
            lines.iter().any(|l| l.contains("QSQLITE")),
            "lines: {lines:?}"
        );
        assert!(
            lines.iter().any(|l| l.contains("QPSQL")),
            "lines: {lines:?}"
        );
    }

    #[test]
    fn qtsql_call_after_overlong_raw_string_fires_1690() {
        // An unterminated raw string past the cap is treated as an
        // ordinary string: it must not swallow the rest of
        // the member, so a driver call on the next line still fires.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let mut text = String::from("auto s = R\"(x");
        text.push_str(&"a".repeat(QT_RAW_STRING_MAX_BYTES + 1));
        text.push_str("\nQSqlDatabase::addDatabase(\"QSQLITE\");\n");
        let src = source_spec(&dir, "db.cpp", &text);
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QSQLITE"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_driver_with_requires_only_in_comment_fires_1690() {
        // A `Requires:`-side comment can name the required package:
        // only the dependency list before the `#` counts.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qtsql.spec",
            "Name: qtsql\nVersion: 1\nRequires: other # qt6-sql-sqlite\n",
        );
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto db = QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QSQLITE"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_driver_with_requires_and_comment_is_quiet_1690() {
        // The package before the `#` still counts.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qtsql.spec",
            "Name: qtsql\nVersion: 1\nRequires: qt6-sql-sqlite # comment\n",
        );
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto db = QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qt_walk_tar_charges_headers_and_padding_1690() {
        // A tar member costs its 512-byte header and its padding as
        // well as its data under the budget: with a 600-byte
        // budget, one 37-byte filler member (512 header + 37 data,
        // then 475 padding to the next header) already exhausts it,
        // so the driver in the second member is never reached.
        // Charging the declared size alone (37 bytes) would find it.
        let filler = [b'A'; 37];
        let driver = b"QSqlDatabase::addDatabase(\"QPSQL\");\n";
        let tar = ustar_members(&[("filler.cpp", &filler), ("db.cpp", driver)]);
        let mut stream = prebuilt::TarStream::new(std::io::Cursor::new(tar));
        let mut state = QtWalkState {
            evidence: QtSourceEvidence::default(),
            budget_left: 600,
        };
        qt_walk_tar(&mut stream, 0, &mut state);
        assert!(
            !state.evidence.drivers.contains("QPSQL"),
            "drivers: {:?}",
            state.evidence.drivers
        );
    }

    #[test]
    fn qtsql_driver_with_scriptlet_requires_only_fires_1659() {
        // `Requires(pre):` / `Requires(post):` are scriptlet deps, not
        // runtime linkage: they do not satisfy the driver requirement.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qtsql.spec",
            "Name: qtsql\nVersion: 1\nRequires(pre): qt6-sql-sqlite\nRequires(post): qt6-sql-sqlite\n",
        );
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto db = QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QSQLITE"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_driver_with_isa_requires_is_quiet_1659() {
        // A macro suffix on the `Requires:` value still counts.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qtsql.spec",
            "Name: qtsql\nVersion: 1\nRequires: qt6-sql-sqlite%{?_isa}\n",
        );
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto db = QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_driver_with_crlf_continued_requires_is_quiet_1659() {
        // A CRLF spec line ends `\\\r\n`: the continuation join
        // must still see the backslash past the `\r`.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qtsql.spec",
            "Name: qtsql\r\nVersion: 1\r\nRequires: qt6-sql-postgresql \\\r\n  qt6-sql-sqlite\r\n",
        );
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto db = QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_driver_with_requires_only_in_prose_sections_fires_1659() {
        // A literal `Requires:` line inside `%description` /
        // `%changelog` is prose, not a dependency: it must not
        // satisfy the driver requirement.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qtsql.spec",
            "Name: qtsql\nVersion: 1\n%description\nRequires: qt6-sql-sqlite\n%changelog\nRequires: qt6-sql-sqlite\n",
        );
        let src = source_spec(
            &dir,
            "db.cpp",
            "auto db = QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QSQLITE"), "line: {}", lines[0]);
    }

    #[test]
    fn qtsql_driver_in_test_dir_is_quiet_1659() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        std::fs::create_dir_all(dir.path().join("tests")).unwrap();
        let src = source_spec(
            &dir,
            "tests/db.cpp",
            "QSqlDatabase::addDatabase(\"QSQLITE\");\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qtsql_driver_in_tarball_fires_1659() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qtsql.spec", "Name: qtsql\nVersion: 1\n");
        let tar = ustar_single("db.cpp", b"QSqlDatabase::addDatabase(\"QPSQL\");\n");
        let archive = source_bytes(&dir, "qtsql-1.0.tar.gz", &gzip_bytes(&tar));
        let results = run_source(vec![spec, archive]);
        let lines = lines_for(&results, "qtsql-driver-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("QPSQL"), "line: {}", lines[0]);
        assert!(
            lines[0].contains("qt6-sql-postgresql"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qml_import_without_requires_fires_1660() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qmlfoo.spec", "Name: qmlfoo\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "main.qml",
            "import QtQuick 2.15\nimport QtQuick.Controls\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qml-import-without-requires");
        assert_eq!(lines.len(), 2, "results: {results:?}");
        assert!(
            lines.iter().any(|l| l.contains("qt6qmlimport(QtQuick)")),
            "lines: {lines:?}"
        );
        assert!(
            lines
                .iter()
                .any(|l| l.contains("qt6qmlimport(QtQuick.Controls)")),
            "lines: {lines:?}"
        );
    }

    #[test]
    fn qml_import_with_requires_is_quiet_1660() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\nRequires: qt6qmlimport(QtQuick)\n",
        );
        let src = source_spec(&dir, "main.qml", "import QtQuick 2.15\n");
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qml-import-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qml_import_with_continued_requires_is_quiet_1660() {
        // A backslash-continued `Requires:` joins before parsing:
        // both modules are seen, so neither import fires.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\nRequires: qt6qmlimport(QtQuick) \\\n    qt6qmlimport(QtQuick.Controls)\n",
        );
        let src = source_spec(
            &dir,
            "main.qml",
            "import QtQuick 2.15\nimport QtQuick.Controls\n",
        );
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qml-import-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qml_own_uri_via_qmldir_is_quiet_1660() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qmlfoo.spec", "Name: qmlfoo\nVersion: 1\n");
        let qmldir = source_spec(&dir, "qmldir", "module org.kde.foo\n");
        let src = source_spec(&dir, "main.qml", "import org.kde.foo 1.0\n");
        let results = run_source(vec![spec, qmldir, src]);
        assert!(
            !has(&results, "qml-import-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qml_own_uri_via_files_is_quiet_1660() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\n%description\nFoo\n%files\n%{_qt6_qmldir}/org/kde/foo/\n",
        );
        let src = source_spec(&dir, "main.qml", "import org.kde.foo 1.0\n");
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qml-import-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qml_own_uri_via_files_file_entry_is_quiet_1660() {
        // A `%files` file entry names the module through its parent
        // directory: the `qmldir` file lives in `org/kde/foo`.
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(
            &dir,
            "qmlfoo.spec",
            "Name: qmlfoo\nVersion: 1\n%description\nFoo\n%files\n%{_qt6_qmldir}/org/kde/foo/qmldir\n",
        );
        let src = source_spec(&dir, "main.qml", "import org.kde.foo 1.0\n");
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qml-import-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qml_quoted_import_is_quiet_1660() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qmlfoo.spec", "Name: qmlfoo\nVersion: 1\n");
        let src = source_spec(&dir, "main.qml", "import \"foo.js\" as Foo\n");
        let results = run_source(vec![spec, src]);
        assert!(
            !has(&results, "qml-import-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn qml_import_in_block_comment_is_quiet_1660() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qmlfoo.spec", "Name: qmlfoo\nVersion: 1\n");
        let src = source_spec(
            &dir,
            "main.qml",
            "/*\nimport QtQuick 2.15\n*/\nimport QtQuick.Controls\n",
        );
        let results = run_source(vec![spec, src]);
        let lines = lines_for(&results, "qml-import-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("qt6qmlimport(QtQuick.Controls)"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qml_import_in_tarball_fires_1660() {
        let dir = tempfile::tempdir().unwrap();
        let spec = source_spec(&dir, "qmlfoo.spec", "Name: qmlfoo\nVersion: 1\n");
        let tar = ustar_single("main.qml", b"import QtQuick 2.15\n");
        let archive = source_bytes(&dir, "qmlfoo-1.0.tar.gz", &gzip_bytes(&tar));
        let results = run_source(vec![spec, archive]);
        let lines = lines_for(&results, "qml-import-without-requires");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("qt6qmlimport(QtQuick)"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn qt_findings_quiet_on_bare_spec_1659_1660() {
        // `check_spec` has no sources to grep, so both findings stay
        // quiet on a bare spec even with no `Requires:` at all.
        let results = run_mini("Name: foo\nVersion: 1\n");
        assert!(
            !has(&results, "qtsql-driver-without-requires"),
            "results: {results:?}"
        );
        assert!(
            !has(&results, "qml-import-without-requires"),
            "results: {results:?}"
        );
    }

    #[test]
    fn non_utf8_spec_file_fires_error_ref126() {
        let results = run_mini_bytes(b"Name: foo\nSummary: na\xefve\n");
        let lines = lines_for(&results, "non-utf8-spec-file");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("E: non-utf8-spec-file"),
            "line: {}",
            lines[0]
        );
        // A clean spec stays quiet.
        let clean = run_mini("Name: foo\n");
        assert!(!has(&clean, "non-utf8-spec-file"), "results: {clean:?}");
    }

    #[test]
    fn nbsp_in_summary_quiet_ref144() {
        // Deliberate divergence from the frozen 2.10.0 reference (upstream
        // rpmlint#554, ledgered): a non-breaking space in a `Summary:` tag
        // line is harmless prose typesetting, not a syntax hazard, so the
        // port stays quiet where the reference warns.
        let results = run_mini("Name: foo\nSummary: bar\u{a0}baz\n");
        let lines = lines_for(&results, "non-break-space");
        assert!(lines.is_empty(), "results: {results:?}");
    }

    #[test]
    fn deprecated_grep_fires_warning_ref803() {
        let results = run_mini("Name: foo\n%build\negrep foo\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep']"),
            "line: {}",
            lines[0]
        );
        // `grep -E` is the sanctioned spelling.
        let clean = run_mini("Name: foo\n%build\ngrep -E foo\n");
        assert!(!has(&clean, "deprecated-grep"), "results: {clean:?}");
    }

    #[test]
    fn deprecated_grep_quiet_on_name_fragments() {
        // The findutils `-regextype` dialect names select a regex dialect
        // for `find`; no grep command runs.
        let results =
            run_mini("Name: foo\n%install\nfind . -regextype posix-egrep -regex '.*\\.c'\n");
        assert!(!has(&results, "deprecated-grep"), "results: {results:?}");
        let results =
            run_mini("Name: foo\n%install\nfind . -regextype posix-fgrep -regex '.*\\.h'\n");
        assert!(!has(&results, "deprecated-grep"), "results: {results:?}");
        // A dotted data file name.
        let results =
            run_mini("Name: foo\n%install\ninstall -m 644 foo.egrep %{buildroot}/usr/share/foo/\n");
        assert!(!has(&results, "deprecated-grep"), "results: {results:?}");
        // A hyphenated helper script name invoked as a command is a
        // different binary, not the deprecated egrep.
        let results = run_mini("Name: foo\n%build\nmy-egrep-helper --check\n");
        assert!(!has(&results, "deprecated-grep"), "results: {results:?}");
        // The suffix rule holds at command position too: a longer name
        // that merely starts with egrep is a different binary or file.
        let results = run_mini("Name: foo\n%build\negrep-helper --check\n");
        assert!(!has(&results, "deprecated-grep"), "results: {results:?}");
        let results = run_mini("Name: foo\n%build\negrep.foo --check\n");
        assert!(!has(&results, "deprecated-grep"), "results: {results:?}");
        let results =
            run_mini("Name: foo\n%install\ninstall -m 644 x %{buildroot}/usr/share/egrep.foo\n");
        assert!(!has(&results, "deprecated-grep"), "results: {results:?}");
        // An assignment value names the command but does not run it.
        let results = run_mini("Name: foo\n%build\nGREPPER=egrep\n");
        assert!(!has(&results, "deprecated-grep"), "results: {results:?}");
        let results = run_mini("Name: foo\n%build\n./configure --with-grep=fgrep\n");
        assert!(!has(&results, "deprecated-grep"), "results: {results:?}");
    }

    #[test]
    fn deprecated_grep_fires_on_command_invocations() {
        // Path invocation.
        let results = run_mini("Name: foo\n%build\n/usr/bin/egrep foo\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep']"),
            "line: {}",
            lines[0]
        );
        // Command substitution.
        let results = run_mini("Name: foo\n%build\ncount=$(egrep -c x file)\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep']"),
            "line: {}",
            lines[0]
        );
        // Pipeline.
        let results = run_mini("Name: foo\n%build\ncat file | fgrep bar\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['fgrep']"),
            "line: {}",
            lines[0]
        );
        // Backtick substitution.
        let results = run_mini("Name: foo\n%build\ncount=`egrep -c x file`\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep']"),
            "line: {}",
            lines[0]
        );
        // Two invocations on one line render as one list detail.
        let results = run_mini("Name: foo\n%build\negrep a; fgrep b\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep', 'fgrep']"),
            "line: {}",
            lines[0]
        );
        // Spaceless pipeline and semicolon separators.
        let results = run_mini("Name: foo\n%build\ncat file|fgrep bar\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['fgrep']"),
            "line: {}",
            lines[0]
        );
        let results = run_mini("Name: foo\n%build\negrep a;fgrep b\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep', 'fgrep']"),
            "line: {}",
            lines[0]
        );
        // Background separator, spaceless and spaced.
        let results = run_mini("Name: foo\n%build\ncat file&egrep bar\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep']"),
            "line: {}",
            lines[0]
        );
        let results = run_mini("Name: foo\n%build\ncat file & fgrep bar\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['fgrep']"),
            "line: {}",
            lines[0]
        );
        // Quoted command names still invoke the command.
        let results = run_mini("Name: foo\n%build\n'egrep' foo\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep']"),
            "line: {}",
            lines[0]
        );
        let results = run_mini("Name: foo\n%build\n\"fgrep\" bar\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['fgrep']"),
            "line: {}",
            lines[0]
        );
        // The backslash-escaped name is the shell alias-bypass idiom: it
        // runs the command, and the pre-gate pattern matched it.
        let results = run_mini("Name: foo\n%build\n\\egrep foo\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep']"),
            "line: {}",
            lines[0]
        );
        // An assignment prefix does not mask a later command word.
        let results = run_mini("Name: foo\n%build\nFOO=bar egrep foo\n");
        let lines = lines_for(&results, "deprecated-grep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: deprecated-grep ['egrep']"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn obsolete_tmpfiles_macro_fires_in_post() {
        let results = run_mini("Name: foo\n%post\n%tmpfiles_create_package\n");
        let lines = lines_for(&results, "obsolete-tmpfiles-macro");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("I: obsolete-tmpfiles-macro %tmpfiles_create_package"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn obsolete_tmpfiles_macro_short_form_fires() {
        let results = run_mini("Name: foo\n%post\n%tmpfiles_create\n");
        let lines = lines_for(&results, "obsolete-tmpfiles-macro");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("I: obsolete-tmpfiles-macro %tmpfiles_create"),
            "line: {}",
            lines[0]
        );
        // The longer macro must not be truncated to its prefix.
        assert!(
            !lines[0].contains("tmpfiles_create_package"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn obsolete_tmpfiles_macro_braced_form_fires() {
        let results = run_mini("Name: foo\n%post\n%{tmpfiles_create}\n");
        let lines = lines_for(&results, "obsolete-tmpfiles-macro");
        assert_eq!(lines.len(), 1, "results: {results:?}");
    }

    #[test]
    fn obsolete_tmpfiles_macro_braced_package_form_fires() {
        let results = run_mini("Name: foo\n%post\n%{tmpfiles_create_package}\n");
        let lines = lines_for(&results, "obsolete-tmpfiles-macro");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("I: obsolete-tmpfiles-macro %{tmpfiles_create_package}"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn obsolete_tmpfiles_macro_outside_scriptlet_is_quiet() {
        // A mention in prose is not a scriptlet call.
        let results = run_mini("Name: foo\n%description\nUses %tmpfiles_create_package.\n");
        assert!(
            !has(&results, "obsolete-tmpfiles-macro"),
            "results: {results:?}"
        );
    }

    #[test]
    fn obsolete_tmpfiles_macro_has_description() {
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        SpecCheck::register_error_details(&config, &mut out);
        let text = out.get_description("obsolete-tmpfiles-macro", &config);
        assert!(
            text.contains("no-ops") && text.contains("file triggers"),
            "description: {text:?}"
        );
    }

    #[test]
    fn obsolete_scriptlet_macro_fires_1663() {
        for spec in [
            "Name: foo\n%post\n%desktop_database_post\n",
            "Name: foo\n%post\n%mime_database_post\n",
            "Name: foo\n%post\n%icon_theme_cache_post\n",
            "Name: foo\n%postun\n%desktop_database_postun\n",
            "Name: foo\n%postun\n%mime_database_postun\n",
            "Name: foo\n%postun\n%icon_theme_cache_postun\n",
            "Name: foo\n%post\n%{desktop_database_post}\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "obsolete-scriptlet-macro");
            assert_eq!(found.len(), 1, "must fire for {spec:?}: {results:?}");
            assert!(
                found[0].contains("W: obsolete-scriptlet-macro"),
                "line: {}",
                found[0]
            );
        }
        // The detail names the macro.
        let results = run_mini("Name: foo\n%post\n%icon_theme_cache_post\n");
        let found = lines_for(&results, "obsolete-scriptlet-macro");
        assert!(
            found[0].contains("%icon_theme_cache_post"),
            "line: {}",
            found[0]
        );
    }

    #[test]
    fn obsolete_scriptlet_macro_quiet_cases_1663() {
        // A live macro, an escaped macro, a commented-out line, a
        // mention in prose, and a call outside any scriptlet all stay
        // quiet.
        for spec in [
            "Name: foo\n%post\n%glib2_gsettings_schema_post\n",
            "Name: foo\n%post\n%%desktop_database_post\n",
            "Name: foo\n%post\n# %desktop_database_post\n",
            "Name: foo\n%description\nUses %desktop_database_post.\n",
            "Name: foo\n%build\n%desktop_database_post\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "obsolete-scriptlet-macro"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn obsolete_scriptlet_macro_has_description() {
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        SpecCheck::register_error_details(&config, &mut out);
        let text = out.get_description("obsolete-scriptlet-macro", &config);
        // The staged TOML text keeps its line breaks; normalize them
        // before matching phrases.
        let flat = text.replace('\n', " ");
        assert!(
            flat.contains("no-ops") && flat.contains("file triggers"),
            "description: {text:?}"
        );
    }

    #[test]
    fn suse_version_gt_guard_fires_1666() {
        for spec in [
            "Name: foo\n%if %{suse_version} > 1600\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if 0%{?suse_version} > 1600\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{sle_version} > 15\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{sles_version} > 15\nBuildRequires: bar\n%endif\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "suse-version-gt-guard");
            assert_eq!(found.len(), 1, "must fire for {spec:?}: {results:?}");
            assert!(
                found[0].contains("W: suse-version-gt-guard"),
                "line: {}",
                found[0]
            );
        }
        // The detail names the operator and the version.
        let results =
            run_mini("Name: foo\n%if %{suse_version} > 1600\nBuildRequires: bar\n%endif\n");
        let found = lines_for(&results, "suse-version-gt-guard");
        assert!(found[0].contains("> 1600"), "line: {}", found[0]);
        // A compound guard mixing macro families flags each bare `>` comparison.
        let results = run_mini(
            "Name: foo\n%if %{suse_version} > 1600 && %{sle_version} > 15\nBuildRequires: bar\n%endif\n",
        );
        let found = lines_for(&results, "suse-version-gt-guard");
        assert_eq!(found.len(), 2, "results: {results:?}");
        // A same-macro compound fires once: the first suspect
        // `%suse_version` comparison is named, and the
        // `%sle_version` / `%sles_version` family sees its first
        // comparison.
        let results = run_mini(
            "Name: foo\n%if %{suse_version} > 1500 && %{suse_version} > 1600\nBuildRequires: bar\n%endif\n",
        );
        let found = lines_for(&results, "suse-version-gt-guard");
        assert_eq!(found.len(), 1, "results: {results:?}");
        let results = run_mini(
            "Name: foo\n%if %{sle_version} > 15 && %{sles_version} > 15\nBuildRequires: bar\n%endif\n",
        );
        let found = lines_for(&results, "suse-version-gt-guard");
        assert_eq!(found.len(), 1, "results: {results:?}");
    }

    #[test]
    fn suse_version_gt_guard_quiet_cases_1666() {
        // `>=`, `<`, `==` and `!=` guards, and a commented-out guard,
        // all stay quiet.
        for spec in [
            "Name: foo\n%if %{suse_version} >= 1600\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{suse_version} < 1600\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{suse_version} == 1600\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{sle_version} != 15\nBuildRequires: bar\n%endif\n",
            "Name: foo\n# %if %{suse_version} > 1600\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "suse-version-gt-guard"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn suse_version_gt_guard_sle15_boundary_quiet() {
        // `> 1500` is the legitimate SLE 15 boundary: SLE 15 is still
        // supported and shares the 1500 number, so the guard must not
        // fire. The same holds for the SLE 12 boundary and for
        // thresholds between the supported releases; only a bare `>`
        // against the current 16xx series silently excludes the named
        // release itself.
        for spec in [
            "Name: foo\n%if 0%{?suse_version} > 1500\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{suse_version} > 1500\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{suse_version} > 1315\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{suse_version} > 1501\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{suse_version} > 1599\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%elif %{suse_version} > 1500\nBuildRequires: bar\n%endif\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "suse-version-gt-guard"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
        // Ancient thresholds are the obsolete check's job, not this
        // warning's.
        let results =
            run_mini("Name: foo\n%if %{suse_version} > 1314\nBuildRequires: bar\n%endif\n");
        assert!(has(&results, "obsolete-suse-version-check"), "{results:?}");
        assert!(!has(&results, "suse-version-gt-guard"), "{results:?}");
        // The current series still fires, including `%elif` and the
        // top of the 16xx range.
        for spec in [
            "Name: foo\n%elif %{suse_version} > 1600\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if %{suse_version} > 1699\nBuildRequires: bar\n%endif\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "suse-version-gt-guard");
            assert_eq!(found.len(), 1, "must fire for {spec:?}: {results:?}");
        }
        // A compound line mixing a quiet SLE boundary with a suspect
        // current-series guard fires once, naming the suspect.
        let results = run_mini(
            "Name: foo\n%if %{suse_version} > 1500 && %{suse_version} > 1600\nBuildRequires: bar\n%endif\n",
        );
        let found = lines_for(&results, "suse-version-gt-guard");
        assert_eq!(found.len(), 1, "results: {results:?}");
        assert!(found[0].contains("> 1600"), "line: {}", found[0]);
    }

    #[test]
    fn suse_version_gt_guard_has_description() {
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        SpecCheck::register_error_details(&config, &mut out);
        let text = out.get_description("suse-version-gt-guard", &config);
        let flat = text.replace('\n', " ");
        assert!(
            flat.contains("excludes") && flat.contains(">="),
            "description: {text:?}"
        );
    }

    #[test]
    fn parse_time_construct_in_tag_fires_1667() {
        for spec in [
            "Name: foo\nVersion: %(date +%Y)\n",
            "Name: foo\nRelease: %{lua:print(1)}\n",
            "Name: foo\nSummary: %{expand:%(echo hi)}\n",
            "Name: foo\nURL: %{load:/etc/foo}\n",
            "Name: foo\n%include /etc/foo.inc\n",
            "Name: foo\n  %include /etc/foo.inc\n",
            "Name: foo\nPatch0: %(foo)\n",
            "Name: foo\n%if %{suse_version} > 1500\nVersion: %(foo)\n%endif\n",
            "Name: foo\nVersion: 1.0%%%(date)\n",
            "Name: foo\nVersion: %%%(date)\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "parse-time-construct-in-tag");
            assert_eq!(found.len(), 1, "must fire for {spec:?}: {results:?}");
            assert!(
                found[0].contains("W: parse-time-construct-in-tag"),
                "line: {}",
                found[0]
            );
        }
        // The detail is the offending line.
        let results = run_mini("Name: foo\nVersion: %(date +%Y)\n");
        let found = lines_for(&results, "parse-time-construct-in-tag");
        assert!(
            found[0].contains("Version: %(date +%Y)"),
            "line: {}",
            found[0]
        );
    }

    #[test]
    fn parse_time_construct_in_tag_quiet_cases_1667() {
        // An escaped construct, a commented-out tag, plain macros,
        // a construct in a shell section, and a lookalike directive
        // all stay quiet.
        for spec in [
            "Name: foo\nVersion: 1.0%%(date)\n",
            "Name: foo\nVersion: 1.0%%%%(date)\n",
            "Name: foo\n# Version: %(date)\n",
            "Name: foo\nVersion: %{version}\n",
            "Name: foo\nVersion: %{?dist}\n",
            "Name: foo\n%build\nmake %(foo)\n",
            "Name: foo\n%description\n%(foo)\n",
            "Name: foo\n%includefoo bar\n",
            // A qualified or macro-numbered tag and a name
            // carrying `_`/`-` are not the tag shape this
            // check reads.
            "Name: foo\nRequires(post): %(foo)\n",
            "Name: foo\nPatch%{n}: %(foo)\n",
            "Name: foo\nFoo_Bar: %(foo)\n",
            "Name: foo\nFoo-Bar: %(foo)\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "parse-time-construct-in-tag"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn parse_time_construct_in_tag_has_description() {
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        SpecCheck::register_error_details(&config, &mut out);
        let text = out.get_description("parse-time-construct-in-tag", &config);
        let flat = text.replace('\n', " ");
        assert!(
            flat.contains("parsed") && flat.contains("%include"),
            "description: {text:?}"
        );
    }

    #[test]
    fn buildroot_write_in_check_fires_1664() {
        for spec in [
            "Name: foo\n%check\nrm -rf %{buildroot}/foo\n",
            "Name: foo\n%check\ninstall -m 755 foo %{buildroot}/usr/bin/foo\n",
            "Name: foo\n%check\nsed -i 's/a/b/' %{buildroot}/foo\n",
            "Name: foo\n%check\nsed --in-place 's/a/b/' $RPM_BUILD_ROOT/foo\n",
            "Name: foo\n%check\n%fdupes %{buildroot}\n",
            "Name: foo\n%check\n%{fdupes} %{buildroot}\n",
            "Name: foo\n%check\npython3 -m compileall %{buildroot}%{python3_sitelib}\n",
            "Name: foo\n%check\nmake check && rm -rf %{buildroot}/foo\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "buildroot-write-in-check");
            assert_eq!(found.len(), 1, "must fire for {spec:?}: {results:?}");
            assert!(
                found[0].contains("E: buildroot-write-in-check"),
                "line: {}",
                found[0]
            );
        }
        // The detail is the offending line.
        let results = run_mini("Name: foo\n%check\nrm -rf %{buildroot}/foo\n");
        let found = lines_for(&results, "buildroot-write-in-check");
        assert!(
            found[0].contains("rm -rf %{buildroot}/foo"),
            "line: {}",
            found[0]
        );
    }

    #[test]
    fn buildroot_write_in_check_quiet_cases_1664() {
        // No buildroot reference, `sed` without `-i`, a commented-out
        // line, the wrong section, a read-only command, an escaped
        // buildroot reference, and a longer command name all stay quiet.
        for spec in [
            "Name: foo\n%check\nrm -f foo\n",
            "Name: foo\n%check\nsed 's/a/b/' %{buildroot}/foo\n",
            "Name: foo\n%check\n# rm -rf %{buildroot}/foo\n",
            "Name: foo\n%build\nrm -rf %{buildroot}/foo\n",
            "Name: foo\n%check\necho %{buildroot}\n",
            "Name: foo\n%check\nrm -rf %%{buildroot}/foo\n",
            "Name: foo\n%check\ninstaller %{buildroot}\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "buildroot-write-in-check"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn buildroot_write_in_check_has_description() {
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        SpecCheck::register_error_details(&config, &mut out);
        let text = out.get_description("buildroot-write-in-check", &config);
        let flat = text.replace('\n', " ");
        assert!(
            flat.contains("must never mutate") && flat.contains("%check"),
            "description: {text:?}"
        );
    }

    #[test]
    fn rust_tier1_arches_empty_fallback_fires_1656() {
        for spec in [
            "Name: foo\n%if \"x%{?rust_tier1_arches}\" == \"x\"\nExclusiveArch: x86_64\n%endif\n",
            "Name: foo\n%if \"x%{?rust_tier1_arches}\" != \"x\"\nExclusiveArch: %{rust_tier1_arches}\n%endif\n",
            "Name: foo\n%if %{defined rust_tier1_arches}\nExclusiveArch: %{rust_tier1_arches}\n%endif\n",
            "Name: foo\n%if %{undefined rust_tier1_arches}\nExclusiveArch: x86_64\n%endif\n",
            "Name: foo\n%ifdef rust_tier1_arches\nExclusiveArch: %{rust_tier1_arches}\n%endif\n",
            "Name: foo\n%ifndef rust_tier1_arches\nExclusiveArch: x86_64\n%endif\n",
            "Name: foo\n%if 0%{?suse_version}\nBuildRequires: a\n%elif \"x%{?rust_tier1_arches}\" == \"x\"\nExclusiveArch: x86_64\n%endif\n",
            "Name: foo\n%if \"%{rust_tier1_arches}\" == \"\"\nExclusiveArch: x86_64\n%endif\n",
            "Name: foo\n%if \"%{?rust_tier1_arches}\" != \"\"\nExclusiveArch: %{rust_tier1_arches}\n%endif\n",
            "Name: foo\nExclusiveArch: %{!?rust_tier1_arches:x86_64}\n",
            "Name: foo\nExclusiveArch: %{!?rust_tier1_arches:%{ix86} x86_64}\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "rust-tier1-arches-empty-fallback");
            assert_eq!(found.len(), 1, "must fire for {spec:?}: {results:?}");
            assert!(
                found[0].contains("W: rust-tier1-arches-empty-fallback"),
                "line: {}",
                found[0]
            );
        }
        // The detail is the offending line.
        let results = run_mini("Name: foo\nExclusiveArch: %{!?rust_tier1_arches:x86_64}\n");
        let found = lines_for(&results, "rust-tier1-arches-empty-fallback");
        assert!(
            found[0].contains("%{!?rust_tier1_arches:x86_64}"),
            "line: {}",
            found[0]
        );
    }

    #[test]
    fn rust_tier1_arches_empty_fallback_quiet_cases_1656() {
        // The bare use, the guarded use with no fallback, a commented-out
        // guard, a changelog mention, a value comparison, and an escaped
        // fallback all stay quiet.
        for spec in [
            "Name: foo\nExclusiveArch: %{rust_tier1_arches}\n",
            "Name: foo\nExclusiveArch: %{?rust_tier1_arches:%{rust_tier1_arches}}\n",
            "Name: foo\n# %if \"x%{?rust_tier1_arches}\" == \"x\"\n",
            "Name: foo\n%changelog\n* Mon Dec 1 2026 - %{!?rust_tier1_arches:x}\n",
            "Name: foo\n%if %{rust_tier1_arches} == \"x86_64\"\nBuildRequires: bar\n%endif\n",
            "Name: foo\n%if \"%{rust_tier1_arches}\" == \"x86_64\"\nBuildRequires: bar\n%endif\n",
            "Name: foo\nExclusiveArch: %%{!?rust_tier1_arches:x86_64}\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "rust-tier1-arches-empty-fallback"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn rust_tier1_arches_empty_fallback_has_description() {
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        SpecCheck::register_error_details(&config, &mut out);
        let text = out.get_description("rust-tier1-arches-empty-fallback", &config);
        let flat = text.replace('\n', " ");
        assert!(
            flat.contains("bare") && flat.contains("rust_tier1_arches"),
            "description: {text:?}"
        );
    }

    #[test]
    fn redundant_gcc_cxx_with_kf6_fires_1658() {
        for spec in [
            "Name: foo\nBuildRequires: gcc-c++\nBuildRequires: kf6-extra-cmake-modules\n",
            "Name: foo\nBuildRequires: kf6-extra-cmake-modules\nBuildRequires: gcc-c++\n",
            "Name: foo\nBuildRequires: gcc-c++ kf6-extra-cmake-modules\n",
            "Name: foo\n%if %{suse_version} > 1500\nBuildRequires: gcc-c++\nBuildRequires: kf6-extra-cmake-modules\n%endif\n",
            "Name: foo\n%if %{suse_version} > 1500\nBuildRequires: gcc-c++\n%endif\n%if 0%{?with_foo}\nBuildRequires: kf6-extra-cmake-modules\n%endif\n",
            "Name: foo\nBuildRequires: kf6-extra-cmake-modules\n%package devel\nBuildRequires: gcc-c++\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "redundant-gcc-cxx-with-kf6-extra-cmake-modules");
            assert_eq!(found.len(), 1, "must fire once for {spec:?}: {results:?}");
            assert!(
                found[0].contains("W: redundant-gcc-cxx-with-kf6-extra-cmake-modules gcc-c++"),
                "line: {}",
                found[0]
            );
        }
        // Two `gcc-c++` lines, one compatible: still a single finding.
        let results = run_mini(
            "Name: foo\n%if %{suse_version} > 1500\nBuildRequires: gcc-c++\n%else\nBuildRequires: gcc-c++\n%endif\nBuildRequires: kf6-extra-cmake-modules\n",
        );
        let found = lines_for(&results, "redundant-gcc-cxx-with-kf6-extra-cmake-modules");
        assert_eq!(found.len(), 1, "results: {results:?}");
    }

    #[test]
    fn redundant_gcc_cxx_with_kf6_quiet_cases_1658() {
        // Either dep alone, a versioned compiler, a `gccNN-c++`
        // compiler, a plain `Requires:`, and deps in mutually
        // exclusive branches of one `%if` all stay quiet.
        for spec in [
            "Name: foo\nBuildRequires: gcc-c++\n",
            "Name: foo\nBuildRequires: kf6-extra-cmake-modules\n",
            "Name: foo\nBuildRequires: gcc-c++ >= 13\nBuildRequires: kf6-extra-cmake-modules\n",
            "Name: foo\nBuildRequires: gcc13-c++\nBuildRequires: kf6-extra-cmake-modules\n",
            "Name: foo\nRequires: gcc-c++\nBuildRequires: kf6-extra-cmake-modules\n",
            "Name: foo\n%if %{suse_version} > 1500\nBuildRequires: gcc-c++\n%else\nBuildRequires: kf6-extra-cmake-modules\n%endif\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "redundant-gcc-cxx-with-kf6-extra-cmake-modules"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn redundant_gcc_cxx_with_kf6_has_description() {
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        SpecCheck::register_error_details(&config, &mut out);
        let text = out.get_description("redundant-gcc-cxx-with-kf6-extra-cmake-modules", &config);
        let flat = text.replace('\n', " ");
        assert!(
            flat.contains("redundant") && flat.contains("kf6-extra-cmake-modules"),
            "description: {text:?}"
        );
    }

    #[test]
    fn libdir_macro_in_noarch_package_fires_warning_ref781() {
        let results = run_mini("Name: foo\nBuildArch: noarch\n%files\n%{_libdir}/foo\n");
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: libdir-macro-in-noarch-package (main package) %{_libdir}/foo"),
            "line: {}",
            lines[0]
        );
    }

    /// #1171: the `_multibuild` flavour shape -- `BuildArch: noarch`
    /// sits in the `%else` branch of the flavour condition while the
    /// `%files` lines sit in the `%if` branch, so no build puts
    /// `%{_libdir}` into a noarch package.
    #[test]
    fn libdir_macro_silent_for_multibuild_opposite_branches_1171() {
        let spec = "Name: foo\n%global flavor @BUILD_FLAVOR@%{nil}\n%if \"%{flavor}\" == \"firefox\"\n%else\nBuildArch: noarch\n%endif\n%if \"%{flavor}\" == \"firefox\"\n%files\n%dir %{_libdir}/firefox\n%files -n %{base_name}-firefox-defaults\n%{_libdir}/firefox/browser/defaults/preferences/foo.js\n%endif\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 0, "results: {results:?}");
    }

    /// #1171, the reported layout with the declaration under the
    /// subpackage's own key: the `BuildArch` line sits textually in
    /// the subpackage's region (after its `%package` header), in
    /// the %else branch, while the subpackage's %files lines are
    /// in the %if branch of the same condition.
    #[test]
    fn libdir_macro_silent_for_subpackage_own_key_opposite_branches_1171() {
        let spec = "Name: foo\n%package -n foo-sub\nSummary: x\n%if \"%{flavor}\" == \"firefox\"\n%files -n foo-sub\n%{_libdir}/foo\n%else\nBuildArch: noarch\n%endif\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 0, "results: {results:?}");
    }

    /// #1171 near-miss: declaration and `%files` line in the SAME
    /// branch of the condition -- the noarch build really carries
    /// the libdir path.
    #[test]
    fn libdir_macro_fires_when_noarch_in_same_branch_1171() {
        let spec = "Name: foo\n%if \"%{flavor}\" == \"firefox\"\nBuildArch: noarch\n%files\n%{_libdir}/foo\n%endif\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 1, "results: {results:?}");
    }

    /// #1171 near-miss: an unconditional `BuildArch: noarch` applies
    /// to `%files` lines under any conditional.
    #[test]
    fn libdir_macro_fires_when_noarch_unconditional_1171() {
        let spec = "Name: foo\nBuildArch: noarch\n%if \"%{flavor}\" == \"firefox\"\n%files\n%{_libdir}/foo\n%endif\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 1, "results: {results:?}");
    }

    /// #1171 near-miss: opposite branches of DIFFERENT conditions
    /// can hold in the same build, so the finding stays.
    #[test]
    fn libdir_macro_fires_for_opposite_branches_of_other_condition_1171() {
        let spec = "Name: foo\n%if \"%{flavor}\" == \"firefox\"\n%else\nBuildArch: noarch\n%endif\n%ifarch x86_64\n%files\n%{_libdir}/foo\n%endif\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 1, "results: {results:?}");
    }

    /// #1171 follow-up: a shared condition in different branches
    /// under *different* outer conditions is still exclusive -- the
    /// outer difference must not stop the scan before the shared
    /// level is examined, or the finding fires spuriously.
    #[test]
    fn libdir_macro_silent_for_shared_condition_nested_under_different_outers_1171() {
        let spec = "Name: foo\n%if \"%{flavor}\" == \"outer1\"\n%if \"%{flavor}\" == \"shared\"\nBuildArch: noarch\n%endif\n%endif\n%if \"%{flavor}\" == \"outer2\"\n%if \"%{flavor}\" == \"shared\"\n%else\n%files\n%{_libdir}/foo\n%endif\n%endif\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 0, "results: {results:?}");
    }

    /// #1171: an `%elif` branch is exclusive with the `%if` branch of
    /// the same construct, so a declaration there does not reach a
    /// `%files` line in the `%if` branch.
    #[test]
    fn libdir_macro_silent_for_elif_branch_1171() {
        let spec = "Name: foo\n%if \"%{flavor}\" == \"firefox\"\nBuildArch: noarch\n%elif \"%{flavor}\" == \"seamonkey\"\n%files\n%{_libdir}/foo\n%endif\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 0, "results: {results:?}");
    }

    /// #1171: `%ifarch` conditions compare the same way -- the
    /// declaration in the `%else` branch does not reach the `%files`
    /// line in the `%ifarch` branch.
    #[test]
    fn libdir_macro_silent_for_ifarch_opposite_branches_1171() {
        let spec = "Name: foo\n%ifarch x86_64\n%else\nBuildArch: noarch\n%endif\n%ifarch x86_64\n%files\n%{_libdir}/foo\n%endif\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 0, "results: {results:?}");
    }

    /// #1171 near-miss: a subpackage whose own conditional
    /// declaration cannot apply still inherits the main package's
    /// unconditional `BuildArch: noarch`.
    #[test]
    fn libdir_macro_fires_for_subpackage_inheriting_main_noarch_1171() {
        let spec = "Name: foo\nBuildArch: noarch\n%package sub\nSummary: sub\n%if \"%{flavor}\" == \"firefox\"\n%else\nBuildArch: noarch\n%endif\n%description sub\nsub.\n%if \"%{flavor}\" == \"firefox\"\n%files sub\n%{_libdir}/foo\n%endif\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "libdir-macro-in-noarch-package");
        assert_eq!(lines.len(), 1, "results: {results:?}");
    }

    /// Negative pin for the removed `mixed-use-of-spaces-and-tabs`
    /// finding: the conventional layout (tab after the colon, spaces
    /// aligning the value) stays silent.
    #[test]
    fn killed_mixed_use_of_spaces_and_tabs_stays_absent() {
        let results = run_mini("Name:\tfoo\nVersion:        1.0\n");
        assert!(
            !has(&results, "mixed-use-of-spaces-and-tabs"),
            "must stay silent: {results:?}"
        );
    }

    #[test]
    fn patch_macro_old_format_fires_error_ref1098() {
        let results = run_mini("Name: foo\n%prep\n%patch1\n");
        let lines = lines_for(&results, "patch-macro-old-format");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("E: patch-macro-old-format"),
            "line: {}",
            lines[0]
        );
        // The modern `%patch -P N` spelling stays quiet.
        let modern = run_mini("Name: foo\nPatch1: Patch1.patch\n%prep\n%patch -P 1\n");
        assert!(
            !has(&modern, "patch-macro-old-format"),
            "results: {modern:?}"
        );
    }

    #[test]
    fn forgeautosetup_counts_as_patch_applying_ref1074() {
        // Upstream rpmlint#1074: %forgeautosetup wraps %autosetup, so patches
        // are deemed applied and patch-not-applied stays quiet. (The shipped
        // default lists it in PatchApplyingMacros; the test config inserts
        // the key explicitly because Config::default() carries no table.)
        let mut config = config_mini();
        config.configuration.insert(
            "PatchApplyingMacros".into(),
            toml::Value::Array(vec![toml::Value::String("forgeautosetup".into())]),
        );
        let results = run_with(
            "Name: foo
Patch0: foo.patch
%prep
%forgeautosetup
%build
",
            &config,
        );
        let quiet = lines_for(&results, "patch-not-applied");
        assert!(quiet.is_empty(), "results: {results:?}");
        // Without any patch-applying macro the finding still fires, with
        // name, level and detail pinned.
        let bare = run_mini(
            "Name: foo
Patch0: foo.patch
%prep
%build
",
        );
        let lines = lines_for(&bare, "patch-not-applied");
        assert_eq!(lines.len(), 1, "results: {bare:?}");
        assert!(
            lines[0].contains("W: patch-not-applied Patch0:"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn patch_applying_macros_list_is_config_extensible() {
        // A distro-specific wrapper added to PatchApplyingMacros is honored.
        let mut config = config_mini();
        config.configuration.insert(
            "PatchApplyingMacros".into(),
            toml::Value::Array(vec![toml::Value::String("myapplypatches".into())]),
        );
        let results = run_with(
            "Name: foo
Patch0: foo.patch
%prep
%myapplypatches
%build
",
            &config,
        );
        let quiet = lines_for(&results, "patch-not-applied");
        assert!(quiet.is_empty(), "results: {results:?}");
    }

    #[test]
    fn patch_applying_macro_dash_n_means_not_applied_ref1074() {
        // Mirror %autosetup: -N means the patches are NOT applied, so the
        // finding fires even though the wrapper macro is present.
        let mut config = config_mini();
        config.configuration.insert(
            "PatchApplyingMacros".into(),
            toml::Value::Array(vec![toml::Value::String("forgeautosetup".into())]),
        );
        let results = run_with(
            "Name: foo
Patch0: foo.patch
%prep
%forgeautosetup -N
%build
",
            &config,
        );
        let lines = lines_for(&results, "patch-not-applied");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: patch-not-applied Patch0:"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn empty_patch_applying_macro_name_is_ignored_ref1074() {
        // A [""] entry must not let a bare "%" line suppress the finding.
        let mut config = config_mini();
        config.configuration.insert(
            "PatchApplyingMacros".into(),
            toml::Value::Array(vec![toml::Value::String("".into())]),
        );
        let results = run_with(
            "Name: foo
Patch0: foo.patch
%prep
%
%build
",
            &config,
        );
        let lines = lines_for(&results, "patch-not-applied");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: patch-not-applied Patch0:"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn patch_applying_macro_outside_prep_warns_ref1074() {
        // Mirror %autopatch: the wrapper outside %prep warns (with its own
        // name in the finding) while still counting the patches as applied.
        let mut config = config_mini();
        config.configuration.insert(
            "PatchApplyingMacros".into(),
            toml::Value::Array(vec![toml::Value::String("forgeautosetup".into())]),
        );
        let results = run_with(
            "Name: foo
Patch0: foo.patch
%prep
%build
%forgeautosetup
",
            &config,
        );
        let lines = lines_for(&results, "%forgeautosetup-not-in-prep");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: %forgeautosetup-not-in-prep"),
            "line: {}",
            lines[0]
        );
        let quiet = lines_for(&results, "patch-not-applied");
        assert!(quiet.is_empty(), "results: {results:?}");
    }

    #[test]
    fn macro_in_changelog_fires_warning_ref739() {
        let results = run_mini("Name: foo\n%changelog\nYou have a %buildroot macro\n");
        let lines = lines_for(&results, "macro-in-%changelog");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: macro-in-%changelog %buildroot"),
            "line: {}",
            lines[0]
        );
        // `%autochangelog` is explicitly exempt.
        let auto = run_mini("Name: foo\n%changelog\n%autochangelog\n");
        assert!(!has(&auto, "macro-in-%changelog"), "results: {auto:?}");
    }

    #[test]
    fn more_than_one_changelog_section_fires_warning_ref937() {
        let results = run_mini(
            "Name: foo\n%changelog\n* Tue Jan 1 2020 A\n- x\n%changelog\n* Wed Jan 2 2020 B\n- y\n",
        );
        let lines = lines_for(&results, "more-than-one-%changelog-section");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: more-than-one-%changelog-section"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn missing_mandatory_sections_fire_warnings() {
        let results = run_mini("Name: foo\nVersion: 1.0\n%description\nfoo\n");
        for (check, level) in [
            ("no-%prep-section", "W"),
            ("no-%build-section", "W"),
            ("no-%install-section", "W"),
            ("no-%check-section", "I"),
        ] {
            let lines = lines_for(&results, check);
            assert_eq!(lines.len(), 1, "missing {check}: {results:?}");
            assert!(
                lines[0].contains(&format!("{level}: {check}")),
                "line: {}",
                lines[0]
            );
        }
    }

    #[test]
    fn missing_check_with_shipped_tests_warns() {
        // C7: a missing %check section is Info on its own, but a Warning
        // when the %files list shows the sources ship test files.
        let with_tests = run_mini(
            "Name: foo\nVersion: 1.0\n%description\nfoo\n%files\n%{python3_sitelib}/foo/tests/__init__.py\n",
        );
        assert!(
            has(&with_tests, "no-%check-section-with-tests"),
            "missing %check with shipped tests must warn: {with_tests:?}"
        );
        assert!(
            has(&with_tests, "no-%check-section"),
            "the blanket Info still fires alongside the Warning: {with_tests:?}"
        );
        // %check present: quiet.
        let checked = run_mini(
            "Name: foo\nVersion: 1.0\n%description\nfoo\n%check\n%pytest\n%files\n%{python3_sitelib}/foo/tests/__init__.py\n",
        );
        assert!(
            !has(&checked, "no-%check-section-with-tests"),
            "a present %check section is quiet: {checked:?}"
        );
        // No tests shipped: only the Info.
        let no_tests =
            run_mini("Name: foo\nVersion: 1.0\n%description\nfoo\n%files\n%{_bindir}/foo\n");
        assert!(
            !has(&no_tests, "no-%check-section-with-tests"),
            "no shipped tests means no Warning: {no_tests:?}"
        );
        // A file merely named test is not a test dir.
        let test_file =
            run_mini("Name: foo\nVersion: 1.0\n%description\nfoo\n%files\n%{_bindir}/test\n");
        assert!(
            !has(&test_file, "no-%check-section-with-tests"),
            "a file named test is not a tests dir: {test_file:?}"
        );
        // A %dir tests entry counts even as the final component.
        let dir_form = run_mini(
            "Name: foo\nVersion: 1.0\n%description\nfoo\n%files\n%dir %{_datadir}/foo/tests\n",
        );
        assert!(
            has(&dir_form, "no-%check-section-with-tests"),
            "%dir tests entry must warn: {dir_form:?}"
        );
        // A %dir stacked after qualifiers marks its entry a directory.
        let stacked_dir = run_mini(
            "Name: foo\nVersion: 1.0\n%description\nfoo\n%files\n%attr(755, root, root) %dir %{_datadir}/foo/tests\n",
        );
        assert!(
            has(&stacked_dir, "no-%check-section-with-tests"),
            "a stacked %dir tests entry must warn: {stacked_dir:?}"
        );
        // A %ghost stacked after qualifiers ships nothing.
        let stacked_ghost = run_mini(
            "Name: foo\nVersion: 1.0\n%description\nfoo\n%files\n%attr(644, root, root) %ghost /usr/share/foo/tests/x.py\n",
        );
        assert!(
            !has(&stacked_ghost, "no-%check-section-with-tests"),
            "a stacked %ghost tests entry must stay quiet: {stacked_ghost:?}"
        );
        // Same for a stacked %exclude.
        let stacked_exclude = run_mini(
            "Name: foo\nVersion: 1.0\n%description\nfoo\n%files\n%attr(755, root, root) %exclude /usr/share/foo/tests/x.py\n",
        );
        assert!(
            !has(&stacked_exclude, "no-%check-section-with-tests"),
            "a stacked %exclude tests entry must stay quiet: {stacked_exclude:?}"
        );
        // A %exclude skips the next entry only: the entry after the
        // excluded one is judged normally.
        let exclude_then_real = run_mini(
            "Name: foo\nVersion: 1.0\n%description\nfoo\n%files\n%exclude /usr/share/foo/tests/x.py /usr/share/foo/tests/\n",
        );
        assert!(
            has(&exclude_then_real, "no-%check-section-with-tests"),
            "an entry after an excluded one must warn: {exclude_then_real:?}"
        );
    }

    #[test]
    fn present_sections_do_not_fire() {
        let results = run_mini(
            "Name: foo\nVersion: 1.0\n%description\nfoo\n%prep\n%build\n%install\n%check\n%files\n%changelog\n",
        );
        for check in [
            "no-%prep-section",
            "no-%build-section",
            "no-%install-section",
            "no-%check-section",
        ] {
            assert!(!has(&results, check), "unexpected {check}: {results:?}");
        }
    }

    #[test]
    fn declarative_build_skips_section_warnings() {
        let results = run_mini("Name: foo\nVersion: 1.0\nBuildSystem: cargo\n%description\nfoo\n");
        for check in [
            "no-%prep-section",
            "no-%build-section",
            "no-%install-section",
            "no-%check-section",
        ] {
            assert!(!has(&results, check), "unexpected {check}: {results:?}");
        }
    }

    #[test]
    fn missing_section_descriptions_resolve() {
        let config = config_mini();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.spec");
        std::fs::write(&path, "Name: foo\n").unwrap();
        let pkg = SpecPkg::open(&path).unwrap();
        let mut check = SpecCheck::new(&config);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_spec(&pkg, &config, &mut out);
        for id in [
            "no-%prep-section",
            "no-%build-section",
            "no-%install-section",
        ] {
            let detail = out.get_description(id, &config);
            assert!(
                !detail.contains("Unknown message"),
                "no --explain description for {id}"
            );
            assert!(!detail.trim().is_empty(), "empty description for {id}");
        }
    }

    /// Negative pin for the deliberately removed Mandriva-policy finding
    /// (`lib-package-without-%mklibname`, issue #531): the input is the
    /// shape that fired pre-removal -- a spec defining a lib subpackage
    /// with no `%mklibname` anywhere -- so re-adding the emission fails
    /// here under plain `cargo test`.
    #[test]
    fn killed_mklibname_finding_stays_absent() {
        let results = run_mini("Name: foo\n%package -n libfoo\n%description\nfoo\n");
        assert!(
            !has(&results, "lib-package-without-%mklibname"),
            "results: {results:?}"
        );
    }

    #[test]
    fn package_dep_lines_with_control_char_fire_per_tag() {
        // Kills the neutered `checkline_package_provides/obsoletes/conflicts`
        // mutants: each delegation must reach `checkline_dep_list` with its
        // tag (the detail carries it; the standalone controlchar probe below
        // emits the same slug with empty details).
        let pkg = SpecPkg {
            name: "test.spec".to_string(),
            lines: Vec::new(),
            current_linenum: std::cell::Cell::new(None),
            utf8: true,
        };
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let check = SpecCheck::new(&config);
        check.checkline_package_provides(&pkg, &mut out, "Provides: foo\x07");
        check.checkline_package_obsoletes(&pkg, &mut out, "Obsoletes: bar\x07");
        check.checkline_package_conflicts(&pkg, &mut out, "Conflicts: baz\x07");
        let results = out.results().to_vec();
        let hits = lines_for(&results, "forbidden-controlchar-found");
        assert_eq!(hits.len(), 3, "results: {results:?}");
        for line in &hits {
            assert!(
                line.contains(": E: forbidden-controlchar-found"),
                "line: {line}"
            );
        }
        for tag in ["Provides:", "Obsoletes:", "Conflicts:"] {
            assert!(
                hits.iter().any(|l| l.contains(tag)),
                "no {tag} detail in: {hits:?}"
            );
        }
    }

    #[test]
    fn forbidden_controlchar_line_fires() {
        // Kills the neutered-`checkline_forbidden_controlchars` mutant: the
        // whole-line probe is a separate path from the dep-list one above.
        let pkg = SpecPkg {
            name: "test.spec".to_string(),
            lines: Vec::new(),
            current_linenum: std::cell::Cell::new(None),
            utf8: true,
        };
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let check = SpecCheck::new(&config);
        check.checkline_forbidden_controlchars(&pkg, &mut out, "Name: foo\x07");
        let results = out.results().to_vec();
        let hits = lines_for(&results, "forbidden-controlchar-found");
        assert_eq!(hits.len(), 1, "results: {results:?}");
        // The line ending at the check name pins both the Warning level
        // and the empty detail (a detail would be appended after it).
        assert!(
            hits[0].ends_with(": W: forbidden-controlchar-found"),
            "line: {}",
            hits[0]
        );
    }

    #[test]
    fn depscript_without_disabling_depgen_fires_warning_ref980() {
        let results = run_mini("Name: foo\n%define __find_provides /bin/true\n");
        let lines = lines_for(&results, "depscript-without-disabling-depgen");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: depscript-without-disabling-depgen"),
            "line: {}",
            lines[0]
        );
        let disabled = run_mini(
            "Name: foo\n%define _use_internal_dependency_generator 0\n%define __find_provides /bin/true\n",
        );
        assert!(
            !has(&disabled, "depscript-without-disabling-depgen"),
            "results: {disabled:?}"
        );
    }

    #[test]
    fn patch_fuzz_is_changed_fires_warning_ref1013() {
        let results = run_mini("Name: foo\n%define _default_patch_fuzz 2\n");
        let lines = lines_for(&results, "patch-fuzz-is-changed");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: patch-fuzz-is-changed"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn python_setup_test_fires_warning_ref1164() {
        let results = run_mini("Name: foo\n%check\n%python_exec setup.py test\n");
        let lines = lines_for(&results, "python-setup-test");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: python-setup-test %python_exec setup.py test"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn python_setup_install_fires_warning_ref1177() {
        // Mirrors the reference fixtures: `setup.py install` and the
        // `%py*_install` macro spellings.
        for cmd in [
            "python3 setup.py install",
            "%python_install",
            "%python3_install",
            "%python312_install",
            "%py3_install",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            let lines = lines_for(&results, "python-setup-install");
            assert_eq!(lines.len(), 1, "for {cmd}: {results:?}");
            assert!(
                lines[0].contains(&format!("W: python-setup-install {cmd}")),
                "line: {}",
                lines[0]
            );
        }
    }

    #[test]
    fn python_module_def_fires_warning_ref1189() {
        let results =
            run_mini("Name: foo\n%{?!python_module:%define python_module() python-%{**}}\n");
        let lines = lines_for(&results, "python-module-def");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: python-module-def"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn python_sitelib_glob_in_files_fires_warning_ref1216() {
        let results = run_mini("Name: foo\n%files\n%{python_sitelib}/*\n");
        let lines = lines_for(&results, "python-sitelib-glob-in-files");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: python-sitelib-glob-in-files"),
            "line: {}",
            lines[0]
        );
        // The bare macro (no glob) stays quiet.
        let plain = run_mini("Name: foo\n%files\n%{python_sitelib}\n");
        assert!(
            !has(&plain, "python-sitelib-glob-in-files"),
            "results: {plain:?}"
        );
    }

    #[test]
    fn license_file_as_doc_fires_on_doc_license_821() {
        let results = run_mini("Name: foo\n%files\n%doc COPYING\n");
        let lines = lines_for(&results, "license-file-as-doc");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: license-file-as-doc"),
            "line: {}",
            lines[0]
        );
        assert!(lines[0].contains("COPYING"), "line: {}", lines[0]);
        // A licence token under %doc is presence: the E stays silent.
        assert!(
            !has(&results, "no-license-file-in-spec"),
            "results: {results:?}"
        );
    }

    #[test]
    fn license_file_as_doc_token_and_case_variants_821() {
        // A path token is reported whole.
        let path = run_mini("Name: foo\n%files\n%doc docs/LICENSE.txt\n");
        let lines = lines_for(&path, "license-file-as-doc");
        assert_eq!(lines.len(), 1, "results: {path:?}");
        assert!(lines[0].contains("docs/LICENSE.txt"), "line: {}", lines[0]);
        // One finding per section even with several licence tokens.
        let multi = run_mini("Name: foo\n%files\n%doc README COPYING NEWS\n");
        let lines = lines_for(&multi, "license-file-as-doc");
        assert_eq!(lines.len(), 1, "results: {multi:?}");
        assert!(lines[0].contains("COPYING"), "line: {}", lines[0]);
        // The token match is case-insensitive.
        let lower = run_mini("Name: foo\n%files\n%doc copying\n");
        assert!(has(&lower, "license-file-as-doc"), "results: {lower:?}");
    }

    #[test]
    fn license_file_as_doc_near_misses_821() {
        // A section already carrying %license is converted.
        let converted = run_mini("Name: foo\n%files\n%license LICENSE\n%doc COPYING\n");
        assert!(
            !has(&converted, "license-file-as-doc"),
            "results: {converted:?}"
        );
        // A qualified %doc line is outside the conversion shape, and
        // the licence token still counts as presence for the E.
        for line in [
            "%doc %attr(0644,root,root) COPYING",
            "%doc %lang(en) COPYING",
        ] {
            let results = run_mini(&format!(
                "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n{line}\n"
            ));
            assert!(
                !has(&results, "license-file-as-doc"),
                "line {line}: {results:?}"
            );
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "line {line}: {results:?}"
            );
        }
        // %docdir declares a directory; it ships no licence file.
        let docdir = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%docdir %{_docdir}/licenses\n%{_bindir}/foo\n",
        );
        assert!(!has(&docdir, "license-file-as-doc"), "results: {docdir:?}");
        assert!(
            has(&docdir, "no-license-file-in-spec"),
            "results: {docdir:?}"
        );
        // A licence-named directory is not a licence file.
        let dir = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%doc LICENSES/\n",
        );
        assert!(!has(&dir, "license-file-as-doc"), "results: {dir:?}");
        assert!(!has(&dir, "no-license-file-in-spec"), "results: {dir:?}");
        // A list-file section's marking is not textually visible.
        let list = run_mini("Name: foo\n%files -f files.list\n%doc COPYING\n");
        assert!(!has(&list, "license-file-as-doc"), "results: {list:?}");
    }

    #[test]
    fn license_file_as_doc_per_section_821() {
        // The converted root stays silent; the unconverted subpackage
        // section fires once.
        let results = run_mini(
            "Name: foo\n%files\n%license LICENSE\n%doc README\n%files bar\n%doc COPYING\n",
        );
        let lines = lines_for(&results, "license-file-as-doc");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("COPYING"), "line: {}", lines[0]);
        assert!(
            !has(&results, "no-license-file-in-spec"),
            "results: {results:?}"
        );
    }

    #[test]
    fn no_license_file_in_spec_fires_821() {
        let results = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%{_bindir}/foo\n",
        );
        let lines = lines_for(&results, "no-license-file-in-spec");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("E: no-license-file-in-spec"),
            "line: {}",
            lines[0]
        );
        // An empty sibling section does not rescue the spec.
        let sibling = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%{_bindir}/foo\n%files doc\n",
        );
        assert!(
            has(&sibling, "no-license-file-in-spec"),
            "results: {sibling:?}"
        );
    }

    #[test]
    fn no_license_file_in_spec_presence_821() {
        // A %license line in any section is presence.
        let sub = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%{_bindir}/foo\n%files bar\n%license LICENSE\n",
        );
        assert!(!has(&sub, "no-license-file-in-spec"), "results: {sub:?}");
        // A licence file shipped as a plain entry is presence.
        let plain = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%{_datadir}/foo/COPYING\n%{_bindir}/foo\n",
        );
        assert!(
            !has(&plain, "no-license-file-in-spec"),
            "results: {plain:?}"
        );
        assert!(!has(&plain, "license-file-as-doc"), "results: {plain:?}");
    }

    #[test]
    fn no_license_file_in_spec_undecidable_821() {
        // List-file sections hide their marking.
        let list = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files -f files.list\n",
        );
        assert!(!has(&list, "no-license-file-in-spec"), "results: {list:?}");
        let mixed = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%{_bindir}/foo\n%files -f x.list extra\n",
        );
        assert!(
            !has(&mixed, "no-license-file-in-spec"),
            "results: {mixed:?}"
        );
        // Directory/glob-only content: the shipped set is not visible.
        let glob = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%dir %{_datadir}/foo\n%{_datadir}/foo/*\n",
        );
        assert!(!has(&glob, "no-license-file-in-spec"), "results: {glob:?}");
        // A bare macro generates entries the scan cannot see.
        let generator = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%{pyproject_files}\n%{_bindir}/foo\n",
        );
        assert!(
            !has(&generator, "no-license-file-in-spec"),
            "results: {generator:?}"
        );
        // Empty and absent %files sections stay silent.
        let empty = run_mini("Name: foo\n%files\n");
        assert!(
            !has(&empty, "no-license-file-in-spec"),
            "results: {empty:?}"
        );
        let absent = run_mini("Name: foo\n");
        assert!(
            !has(&absent, "no-license-file-in-spec"),
            "results: {absent:?}"
        );
    }

    #[test]
    fn no_license_file_in_spec_scoping_821() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // A build-metadata directory entry: the build system assembles
        // the installed tree, licence files included.
        let info = run("%{_bindir}/foo\n%{python_sitelib}/foo-%{version}.dist-info\n");
        assert!(!has(&info, "no-license-file-in-spec"), "results: {info:?}");
        // A public-domain dedication has no licence file to mark.
        let pd = run_mini(
            "Name: foo\nLicense:        SUSE-Public-Domain\nSource:         foo-1.0.tar.gz\n%files\n%{_bindir}/foo\n",
        );
        assert!(!has(&pd, "no-license-file-in-spec"), "results: {pd:?}");
        // No archive source: the package is assembled from local files.
        let local = run_mini("Name: foo\nLicense:        MIT\n%files\n%{_bindir}/foo\n");
        assert!(
            !has(&local, "no-license-file-in-spec"),
            "results: {local:?}"
        );
        // Documentation-only content.
        let docs = run("%doc README\n%{_docdir}/foo/notes.txt\n");
        assert!(!has(&docs, "no-license-file-in-spec"), "results: {docs:?}");
        // An extension-less entry outside the exec locations is a
        // directory name as often as a file name: not explicit.
        let dir_entry = run("%{_datadir}/foo\n");
        assert!(
            !has(&dir_entry, "no-license-file-in-spec"),
            "results: {dir_entry:?}"
        );
        // A licence glob on a %doc line ships the licence file among
        // its matches.
        let glob = run("%doc COPY* README*\n%{_bindir}/foo\n");
        assert!(!has(&glob, "no-license-file-in-spec"), "results: {glob:?}");
        assert!(!has(&glob, "license-file-as-doc"), "results: {glob:?}");
        // A gem source: the installer assembles the whole tree.
        let gem = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.gem\n%files\n%{_bindir}/foo\n",
        );
        assert!(!has(&gem, "no-license-file-in-spec"), "results: {gem:?}");
        // Licence names beyond the conversion predicate still count
        // as shipped: suffixed, abbreviated and brace-grouped names,
        // and the Debian copyright file. None of them is the
        // spec-cleaner conversion shape, so the W stays silent too.
        for body in [
            "%doc LICENSE_GPL\n%{_bindir}/foo\n",
            "%doc licence-LGPL.txt\n%{_bindir}/foo\n",
            "%doc debian/copyright\n%{_bindir}/foo\n",
            "%doc docs/{COPYING,README}\n%{_bindir}/foo\n",
            "%{_datadir}/foo/gpl-2.0.txt\n%{_bindir}/foo\n",
        ] {
            let results = run(body);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "body {body}: {results:?}"
            );
            assert!(
                !has(&results, "license-file-as-doc"),
                "body {body}: {results:?}"
            );
        }
    }

    #[test]
    fn no_license_file_defaultdocdir_is_doc_location_822() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // Documentation under the canonical doc macro alone is a
        // documentation-only package: the E stays silent.
        let docs = run("%{_defaultdocdir}/%{name}/manual.pdf\n");
        assert!(!has(&docs, "no-license-file-in-spec"), "results: {docs:?}");
        // A doc entry does not rescue a package that also ships a
        // binary with no licence file marked.
        let mixed = run("%{_defaultdocdir}/%{name}/manual.pdf\n%{_bindir}/foo\n");
        assert!(has(&mixed, "no-license-file-in-spec"), "results: {mixed:?}");
    }

    #[test]
    fn no_license_file_missingok_licence_line_822() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // A leading %missingok qualifier does not hide the licence
        // entry behind it.
        let marked = run("%missingok %{_datadir}/foo/COPYING\n%{_bindir}/foo\n");
        assert!(
            !has(&marked, "no-license-file-in-spec"),
            "results: {marked:?}"
        );
        // %missingok on a non-licence entry is not presence.
        let other = run("%missingok %{_sysconfdir}/foo.conf\n%{_bindir}/foo\n");
        assert!(has(&other, "no-license-file-in-spec"), "results: {other:?}");
    }

    #[test]
    fn no_license_file_license_tag_case_and_spdx_822() {
        let run = |license: &str| {
            run_mini(&format!(
                "Name: foo\n{license}\nSource:         foo-1.0.tar.gz\n%files\n%{{_bindir}}/foo\n"
            ))
        };
        // rpmspec accepts a lowercase tag; a public-domain-only value
        // still exempts, in either case.
        for tag in [
            "License:        SUSE-Public-Domain",
            "license:        SUSE-Public-Domain",
            "LICENSE:        (SUSE-Public-Domain)",
        ] {
            let results = run(tag);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "tag {tag}: {results:?}"
            );
        }
        // A public-domain identifier inside a larger SPDX expression
        // is not a dedication: the E fires.
        for tag in [
            "License:        MIT AND SUSE-Public-Domain",
            "license:        MIT AND SUSE-Public-Domain",
        ] {
            let results = run(tag);
            assert!(
                has(&results, "no-license-file-in-spec"),
                "tag {tag}: {results:?}"
            );
        }
        // An expression naming only public-domain identifiers, joined
        // by an SPDX operator, stays exempt.
        let both = run("License:        SUSE-Public-Domain AND Public-Domain");
        assert!(!has(&both, "no-license-file-in-spec"), "results: {both:?}");
    }

    #[test]
    fn no_license_file_license_ref_public_domain_825() {
        let run = |license: &str| {
            run_mini(&format!(
                "Name: foo\n{license}\nSource:         foo-1.0.tar.gz\n%files\n%{{_bindir}}/foo\n"
            ))
        };
        // A `LicenseRef-` identifier counts by the identifier it
        // references: a public-domain ref is a public-domain-only
        // tag, in either tag case and parenthesised.
        for tag in [
            "License:        LicenseRef-SUSE-Public-Domain",
            "License:        LicenseRef-Public-Domain",
            "license:        LicenseRef-SUSE-Public-Domain",
            "LICENSE:        (LicenseRef-SUSE-Public-Domain)",
        ] {
            let results = run(tag);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "tag {tag}: {results:?}"
            );
        }
        // A ref to a real licence is not a dedication, and a
        // public-domain ref inside a larger expression does not
        // make the expression one either: the E fires.
        for tag in [
            "License:        LicenseRef-Apache-2.0",
            "License:        LicenseRef-SUSE-Public-Domain AND MIT",
            "License:        MIT AND LicenseRef-SUSE-Public-Domain",
        ] {
            let results = run(tag);
            assert!(
                has(&results, "no-license-file-in-spec"),
                "tag {tag}: {results:?}"
            );
        }
    }

    #[test]
    fn no_license_file_unbraced_generator_macro_822() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // The unbraced generator form is as opaque to the text scan
        // as the braced form: the E stays silent.
        for body in [
            "%pyproject_files\n%{_bindir}/foo\n",
            "%{_bindir}/foo\n%pyproject_files\n",
        ] {
            let results = run(body);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "body {body}: {results:?}"
            );
        }
        // A directive word does not mark the section opaque.
        let directive = run("%docdir %{_defaultdocdir}/foo\n%{_bindir}/foo\n");
        assert!(
            has(&directive, "no-license-file-in-spec"),
            "results: {directive:?}"
        );
    }

    #[test]
    fn license_marking_joined_stem_presence_822() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // The conversion predicate fires the W on a prefix-joined
        // stem, so the same line establishes presence: the E stays
        // silent and the two findings never contradict.
        let doc = run("%doc FOOCOPYING\n%{_bindir}/foo\n");
        assert!(has(&doc, "license-file-as-doc"), "results: {doc:?}");
        assert!(!has(&doc, "no-license-file-in-spec"), "results: {doc:?}");
        // A plain entry with a prefix-joined stem is presence too.
        let plain = run("%{_datadir}/foo/FOOCOPYING\n%{_bindir}/foo\n");
        assert!(
            !has(&plain, "no-license-file-in-spec"),
            "results: {plain:?}"
        );
        assert!(!has(&plain, "license-file-as-doc"), "results: {plain:?}");
        // A stem buried in a longer word is neither shape: no W, and
        // the E fires.
        let buried = run("%doc LICENSES\n%{_bindir}/foo\n");
        assert!(!has(&buried, "license-file-as-doc"), "results: {buried:?}");
        assert!(
            has(&buried, "no-license-file-in-spec"),
            "results: {buried:?}"
        );
    }

    #[test]
    fn license_file_as_doc_detail_is_the_token_alone_823() {
        // The token match runs through the whitespace that ends
        // it; the reported detail is the token alone.
        let results = run_mini("Name: foo\n%files\n%doc README COPYING NEWS\n");
        let lines = lines_for(&results, "license-file-as-doc");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].ends_with("COPYING"), "line: {}", lines[0]);
    }

    #[test]
    fn no_license_file_bare_license_line_marks_nothing_823() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // A bare `%license` line carries no entry token: it marks
        // no licence file, so the E fires.
        let bare = run("%license\n%{_bindir}/foo\n");
        assert!(has(&bare, "no-license-file-in-spec"), "results: {bare:?}");
        // ...and it does not convert a `%doc` licence line either.
        let doc = run("%license\n%doc COPYING\n%{_bindir}/foo\n");
        assert!(has(&doc, "license-file-as-doc"), "results: {doc:?}");
        // A `%license` line carrying a file is presence (control).
        let marked = run("%license LICENSE\n%{_bindir}/foo\n");
        assert!(
            !has(&marked, "no-license-file-in-spec"),
            "results: {marked:?}"
        );
    }

    #[test]
    fn no_license_file_dir_line_marks_all_tokens_directories_823() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // Every token on a `%dir` line is a directory: the second
        // directory's licence name is a directory name, not a
        // shipped licence file, so the E fires.
        let dirs = run("%dir %{_datadir}/foo %{_datadir}/COPYING\n%{_bindir}/foo\n");
        assert!(has(&dirs, "no-license-file-in-spec"), "results: {dirs:?}");
        // The flag is the line's: a licence file on the next entry
        // line is still presence.
        let after =
            run("%dir %{_datadir}/foo %{_datadir}/bar\n%{_datadir}/foo/COPYING\n%{_bindir}/foo\n");
        assert!(
            !has(&after, "no-license-file-in-spec"),
            "results: {after:?}"
        );
    }

    #[test]
    fn no_license_file_pure_macro_tokens_are_generators_823() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // Concatenated and nested braced macros are pure macro
        // text: the entries they generate are invisible to the
        // scan, so the section is undecidable and the E stays
        // silent.
        for body in [
            "%{foo}%{bar}\n%{_bindir}/foo\n",
            "%{expand:%{foo}}\n%{_bindir}/foo\n",
        ] {
            let results = run(body);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "body {body}: {results:?}"
            );
        }
        // A macro-composed path carries literal text and stays a
        // judged entry: the E fires.
        let path = run("%{_bindir}/%{name}\n");
        assert!(has(&path, "no-license-file-in-spec"), "results: {path:?}");
    }

    #[test]
    fn no_license_file_info_entry_shapes_823() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // A file under a build-metadata directory marks the
        // section: the build system assembled that tree. A glob
        // naming the metadata directory itself does too.
        for body in [
            "%{python3_sitelib}/foo-1.0.dist-info/METADATA\n%{_bindir}/foo\n",
            "%{python3_sitelib}/foo.egg-info/PKG-INFO\n%{_bindir}/foo\n",
            "%{python3_sitelib}/*.egg-info\n%{_bindir}/foo\n",
            "%{python3_sitelib}/foo-%{version}*-info\n%{_bindir}/foo\n",
        ] {
            let results = run(body);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "body {body}: {results:?}"
            );
        }
        // A plain `*-info` data name is not build metadata, and
        // neither is an `*info` glob: the E fires.
        for body in [
            "%{_datadir}/foo-info\n%{_bindir}/foo\n",
            "%{_datadir}/foo*info\n%{_bindir}/foo\n",
        ] {
            let results = run(body);
            assert!(
                has(&results, "no-license-file-in-spec"),
                "body {body}: {results:?}"
            );
        }
    }

    #[test]
    fn no_license_file_glob_prefix_boundary_823() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // A glob whose literal prefix runs the stem into a longer
        // word is the buried-stem shape, exactly like the plain
        // name: the E fires, and the W does not fire either.
        let buried = run("%doc COPYINGFOO*\n%{_bindir}/foo\n");
        assert!(
            has(&buried, "no-license-file-in-spec"),
            "results: {buried:?}"
        );
        assert!(!has(&buried, "license-file-as-doc"), "results: {buried:?}");
        // A stem prefix, or the stem closed by a boundary, still
        // counts: the glob ships the licence file among its
        // matches.
        for body in [
            "%doc LICEN*\n%{_bindir}/foo\n",
            "%doc LICENSE-*\n%{_bindir}/foo\n",
        ] {
            let results = run(body);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "body {body}: {results:?}"
            );
        }
    }

    #[test]
    fn no_license_file_copying_digit_suffix_825() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // `COPYING` closed by a digit run is the GNU licence file
        // with its version glued on (`COPYING3`): presence counts,
        // under %doc and as a plain entry. The digit run may close
        // on a non-alphanumeric boundary too (`COPYING3.LIB`, the
        // file GCC ships; `COPYING3.txt`). The name is beyond the
        // conversion predicate, so the W stays silent too.
        for body in [
            "%doc COPYING3\n%{_bindir}/foo\n",
            "%{_datadir}/foo/COPYING3\n%{_bindir}/foo\n",
            "%doc COPYING3.LIB\n%{_bindir}/foo\n",
            "%{_datadir}/foo/COPYING3.LIB\n%{_bindir}/foo\n",
            "%doc COPYING3.txt\n%{_bindir}/foo\n",
            "%{_datadir}/foo/COPYING3.txt\n%{_bindir}/foo\n",
        ] {
            let results = run(body);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "body {body}: {results:?}"
            );
            assert!(
                !has(&results, "license-file-as-doc"),
                "body {body}: {results:?}"
            );
        }
        // A stem running into letters — or digits followed by more
        // word — is a longer word, not the licence file: the E fires.
        for body in [
            "%doc COPYINGFOO\n%{_bindir}/foo\n",
            "%doc COPYING3X\n%{_bindir}/foo\n",
            "%doc COPYING3X.txt\n%{_bindir}/foo\n",
        ] {
            let results = run(body);
            assert!(
                has(&results, "no-license-file-in-spec"),
                "body {body}: {results:?}"
            );
        }
    }

    #[test]
    fn glob_prefix_copying_digit_suffix_840() {
        // The glob prefix tests mirror the plain name test's
        // `COPYING`+digits rule: a digit run closed by the end of the
        // prefix or a non-alphanumeric boundary carries the stem, and
        // a digit run running into a letter buries it, exactly as the
        // plain test accepts `COPYING3` and rejects `COPYING3X`.
        for name in ["COPYING3*", "COPYING30*", "COPYING3.LIB*", "COPYING3-*"] {
            assert!(glob_prefix_carries_licence(name), "{name}");
            assert!(!glob_prefix_buries_licence_stem(name), "{name}");
        }
        for name in ["COPYING3X*", "COPYING3X.txt*"] {
            assert!(!glob_prefix_carries_licence(name), "{name}");
            assert!(glob_prefix_buries_licence_stem(name), "{name}");
        }
    }

    #[test]
    fn no_license_file_doc_glob_copying_digit_letter_suffix_840() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // A `%doc` glob running `COPYING` into digits and then a
        // letter names only longer words (the buried-stem shape), so
        // the section stays decidable and the E fires, as it does for
        // the plain name `COPYING3X`.
        let buried = run("%doc COPYING3X*\n%{_bindir}/foo\n");
        assert!(
            has(&buried, "no-license-file-in-spec"),
            "results: {buried:?}"
        );
        // The digit-suffixed glob ships the licence file among its
        // matches: presence, and the E stays silent.
        let digit = run("%doc COPYING3*\n%{_bindir}/foo\n");
        assert!(
            !has(&digit, "no-license-file-in-spec"),
            "results: {digit:?}"
        );
    }

    #[test]
    fn archive_source_extension_boundary_840() {
        // Every archive extension goes through the boundary-aware
        // test: an extension running into a longer word names no
        // archive, so with no other source the package counts as
        // assembled from local files and the E stays silent.
        for source in ["foo-1.0.tarball", "foo-1.0.zippo", "foo-1.0.crates"] {
            let results = run_mini(&format!(
                "Name: foo\nLicense:        MIT\nSource:         {source}\n%files\n%{{_bindir}}/foo\n"
            ));
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "source {source}: {results:?}"
            );
        }
        // The same extensions closed by a boundary or the end of the
        // value still name an archive (controls): the E fires.
        for source in ["foo-1.0.tar.gz", "foo-1.0.zip", "foo-1.0.crate"] {
            let results = run_mini(&format!(
                "Name: foo\nLicense:        MIT\nSource:         {source}\n%files\n%{{_bindir}}/foo\n"
            ));
            assert!(
                has(&results, "no-license-file-in-spec"),
                "source {source}: {results:?}"
            );
        }
    }

    #[test]
    fn license_scan_dir_flag_passes_generator_tokens_840() {
        // A mid-line `%dir` flag belongs to the next judged entry:
        // generator tokens of either spelling pass it through, so the
        // licence name after `%dir <generator>` is judged a directory
        // in both spellings and establishes no presence.
        let config = config_mini();
        let check = SpecCheck::new(&config);
        for generator in ["%{expand:%{foo}}", "%pyproject_files"] {
            let mut scan = FilesSectionScan::default();
            check.scan_license_entries(
                &mut scan,
                &["/x/foo", "%dir", generator, "/y/COPYING"],
                false,
                false,
            );
            assert!(scan.has_generator_macro, "generator {generator}");
            assert!(!scan.plain_license_entry, "generator {generator}");
        }
        // The flag still applies to the next judged entry (control),
        // and a licence entry with no flag is presence (control).
        let mut scan = FilesSectionScan::default();
        check.scan_license_entries(&mut scan, &["/x/foo", "%dir", "/y/COPYING"], false, false);
        assert!(!scan.plain_license_entry);
        let mut scan = FilesSectionScan::default();
        check.scan_license_entries(&mut scan, &["/y/COPYING"], false, false);
        assert!(scan.plain_license_entry);
    }

    #[test]
    fn no_license_file_gemspec_source_is_not_an_assembled_package_823() {
        // A `.gemspec` is a recipe text, not a gem: next to the
        // tarball it does not make the tree installer-assembled,
        // so the E fires.
        let gemspec = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\nSource1:        foo.gemspec\n%files\n%{_bindir}/foo\n",
        );
        assert!(
            has(&gemspec, "no-license-file-in-spec"),
            "results: {gemspec:?}"
        );
        // A `.gem` source still assembles the whole tree (control).
        let gem = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\nSource1:        foo-1.0.gem\n%files\n%{_bindir}/foo\n",
        );
        assert!(!has(&gem, "no-license-file-in-spec"), "results: {gem:?}");
    }

    #[test]
    fn no_license_file_wheel_suffix_shapes_823() {
        // A `.whl2` name is not a wheel: it is neither an assembled
        // package nor, on its own, an archive source, so with no
        // other source the E stays silent.
        let suffixed = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.whl2\n%files\n%{_bindir}/foo\n",
        );
        assert!(
            !has(&suffixed, "no-license-file-in-spec"),
            "results: {suffixed:?}"
        );
        // A real wheel source assembles the tree (control): the E
        // stays silent even though no licence file is marked.
        let wheel = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.whl\n%files\n%{_bindir}/foo\n",
        );
        assert!(
            !has(&wheel, "no-license-file-in-spec"),
            "results: {wheel:?}"
        );
        // A tarball beside the suffixed name is an archive source:
        // the E fires (control for the archive gate itself).
        let tarball = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\nSource1:        foo-1.0.whl2\n%files\n%{_bindir}/foo\n",
        );
        assert!(
            has(&tarball, "no-license-file-in-spec"),
            "results: {tarball:?}"
        );
    }

    #[test]
    fn no_license_file_tags_collect_in_preambles_only_823() {
        // A `License:` line inside %description is prose, not a
        // tag: the public-domain exemption does not apply.
        let desc = run_mini(
            "Name: foo\nSource:         foo-1.0.tar.gz\n%description\nLicense: SUSE-Public-Domain\n%files\n%{_bindir}/foo\n",
        );
        assert!(has(&desc, "no-license-file-in-spec"), "results: {desc:?}");
        // A `Source` line inside %changelog is an entry, not a
        // tag: it does not make the source an assembled package.
        let chlog = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%files\n%{_bindir}/foo\n%changelog\n* Tue Jan 01 2026 Foo <foo@example.com>\nSource: foo-1.0.gem\n",
        );
        assert!(has(&chlog, "no-license-file-in-spec"), "results: {chlog:?}");
        // A `Source` line inside %description does not create an
        // archive source either: without one the E stays silent.
        let desc_source = run_mini(
            "Name: foo\nLicense:        MIT\n%description\nSource: foo-1.0.tar.gz\n%files\n%{_bindir}/foo\n",
        );
        assert!(
            !has(&desc_source, "no-license-file-in-spec"),
            "results: {desc_source:?}"
        );
        // A subpackage preamble is a preamble: its `License:` tag
        // still collects (control).
        let sub = run_mini(
            "Name: foo\nSource:         foo-1.0.tar.gz\n%files\n%{_bindir}/foo\n%package doc\nLicense:        SUSE-Public-Domain\n%files doc\n%doc README\n",
        );
        assert!(!has(&sub, "no-license-file-in-spec"), "results: {sub:?}");
    }

    #[test]
    fn no_license_file_doc_directory_indeterminate_831() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // A bare-directory %doc argument ships whatever %install left
        // in it, licence file or not: the E stays silent (dbench).
        let dir = run("%{_bindir}/foo\n%doc %{_docdir}/foo\n");
        assert!(!has(&dir, "no-license-file-in-spec"), "results: {dir:?}");
        assert!(!has(&dir, "license-file-as-doc"), "results: {dir:?}");
        // The trailing-slash form names the same shape.
        let slash = run("%{_bindir}/foo\n%doc docs/\n");
        assert!(
            !has(&slash, "no-license-file-in-spec"),
            "results: {slash:?}"
        );
        // The E is spec-level: an indeterminate entry in a sibling
        // section silences it for the whole spec.
        let sibling = run_mini(&format!(
            "{hdr}%files\n%{{_bindir}}/foo\n%doc README.md\n%files doc\n%doc %{{_docdir}}/foo\n"
        ));
        assert!(
            !has(&sibling, "no-license-file-in-spec"),
            "results: {sibling:?}"
        );
        // Plain %doc files stay decidable: the E fires.
        let dotted = run("%{_bindir}/foo\n%doc README.md NEWS.txt\n");
        assert!(
            has(&dotted, "no-license-file-in-spec"),
            "results: {dotted:?}"
        );
        // A bare %doc name is a file the packager names individually;
        // its basename is the evidence, and it carries no stem.
        let bare = run("%{_bindir}/foo\n%doc README ChangeLog\n");
        assert!(has(&bare, "no-license-file-in-spec"), "results: {bare:?}");
        // An extension-less %doc path in an exec location names a
        // file, as elsewhere in the scan.
        let exec = run("%{_bindir}/foo\n%doc %{_bindir}/foodoc\n");
        assert!(has(&exec, "no-license-file-in-spec"), "results: {exec:?}");
    }

    #[test]
    fn no_license_file_doc_glob_indeterminate_832() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let run = |body: &str| run_mini(&format!("{hdr}%files\n{body}"));
        // A %doc glob constrains nothing about its matches: the E
        // stays silent (viruskiller).
        let glob = run("%{_bindir}/foo\n%doc doc/*\n");
        assert!(!has(&glob, "no-license-file-in-spec"), "results: {glob:?}");
        assert!(!has(&glob, "license-file-as-doc"), "results: {glob:?}");
        // A bare wildcard and a non-licence prefix are the same shape.
        for body in ["%{_bindir}/foo\n%doc *\n", "%{_bindir}/foo\n%doc README*\n"] {
            let results = run(body);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "body {body}: {results:?}"
            );
        }
        // The E is spec-level: a glob in a sibling section silences
        // it for the whole spec.
        let sibling = run_mini(&format!(
            "{hdr}%files\n%{{_bindir}}/foo\n%doc README.md\n%files doc\n%doc doc/*\n"
        ));
        assert!(
            !has(&sibling, "no-license-file-in-spec"),
            "results: {sibling:?}"
        );
        // A glob whose prefix reaches a licence stem is affirmative
        // presence, as before: silent through presence, not opacity.
        let stem = run("%{_bindir}/foo\n%doc LICENSE-*\n");
        assert!(!has(&stem, "no-license-file-in-spec"), "results: {stem:?}");
        // A glob on a plain entry is not this shape: the section
        // stays decidable on its explicit entries and the E fires.
        let plain = run("%{_datadir}/foo/*\n%{_bindir}/foo\n%doc README.md\n");
        assert!(has(&plain, "no-license-file-in-spec"), "results: {plain:?}");
    }

    #[test]
    fn no_license_file_install_copy_presence_833() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let files = "%files\n%{_bindir}/foo\n%{_docdir}/%{name}/\n";
        let run = |install: &str| run_mini(&format!("{hdr}%install\n{install}\n{files}"));
        // The gnulib shape: the licence files ride a multi-source
        // copy into the shipped docdir, beside non-licence sources,
        // one of them a licence glob.
        let gnulib = run(
            "cp -p doc/gnulib.html NEWS COPYING ChangeLog doc/COPYING* %{buildroot}%{_docdir}/%{name}/",
        );
        assert!(
            !has(&gnulib, "no-license-file-in-spec"),
            "results: {gnulib:?}"
        );
        // A standalone `>&` / `<&` redirection takes its target
        // as the next word: the target is not a positional
        // argument, so the docdir destination still anchors.
        for redir in [">&", "<&"] {
            let redirected = run(&format!(
                "cp COPYING %{{buildroot}}%{{_docdir}}/%{{name}}/ {redir} log"
            ));
            assert!(
                !has(&redirected, "no-license-file-in-spec"),
                "results: {redirected:?}"
            );
        }
        // A value-taking flag's value is not an argument: the mode
        // is skipped and the destination is the final argument.
        let install = run("install -m 644 COPYING %{buildroot}%{_docdir}/%{name}");
        assert!(
            !has(&install, "no-license-file-in-spec"),
            "results: {install:?}"
        );
        // The macro spelling of the command, the canonical docdir
        // macro and a buildroot variable prefix.
        let macro_cmd = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%install\n%{__cp} COPYING $RPM_BUILD_ROOT%{_defaultdocdir}/%{name}/\n%files\n%{_bindir}/foo\n%{_defaultdocdir}/%{name}/\n",
        );
        assert!(
            !has(&macro_cmd, "no-license-file-in-spec"),
            "results: {macro_cmd:?}"
        );
        // A command after a `&&` separator is at command position.
        let chained = run(
            "mkdir -p %{buildroot}%{_docdir}/%{name} && cp COPYING %{buildroot}%{_docdir}/%{name}/",
        );
        assert!(
            !has(&chained, "no-license-file-in-spec"),
            "results: {chained:?}"
        );
        // The destination names the licence file itself; its parent
        // directory is the shipped entry that anchors the copy.
        let filed = run("cp COPYING %{buildroot}%{_docdir}/%{name}/COPYING");
        assert!(
            !has(&filed, "no-license-file-in-spec"),
            "results: {filed:?}"
        );
        // The `-t` value is the destination: the copy lands in the
        // target directory and every positional argument is a source.
        let target = run("install -t %{buildroot}%{_docdir}/%{name} COPYING");
        assert!(
            !has(&target, "no-license-file-in-spec"),
            "results: {target:?}"
        );
    }

    #[test]
    fn no_license_file_install_copy_near_misses_833() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let files = "%files\n%{_bindir}/foo\n%{_docdir}/%{name}/\n";
        let run = |install: &str| run_mini(&format!("{hdr}%install\n{install}\n{files}"));
        // A copy of non-licence files into the docdir.
        let readme = run("cp -p README NEWS %{buildroot}%{_docdir}/%{name}/");
        assert!(
            has(&readme, "no-license-file-in-spec"),
            "results: {readme:?}"
        );
        // A licence file copied somewhere other than the docdir.
        let datadir = run("cp COPYING %{buildroot}%{_datadir}/%{name}/");
        assert!(
            has(&datadir, "no-license-file-in-spec"),
            "results: {datadir:?}"
        );
        // The same, into a non-docdir directory the spec does ship:
        // only the destination test keeps the E firing here, the
        // anchor alone would accept the copy.
        let shipped_datadir = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%install\ncp COPYING %{buildroot}%{_datadir}/%{name}/\n%files\n%{_bindir}/foo\n%{_datadir}/%{name}/\n",
        );
        assert!(
            has(&shipped_datadir, "no-license-file-in-spec"),
            "results: {shipped_datadir:?}"
        );
        // The destination directory is shipped by no %files section.
        let unshipped = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%install\ncp COPYING %{buildroot}%{_docdir}/%{name}/\n%files\n%{_bindir}/foo\n",
        );
        assert!(
            has(&unshipped, "no-license-file-in-spec"),
            "results: {unshipped:?}"
        );
        // The same copy in %prep never reaches the shipped tree.
        let prep = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%prep\ncp COPYING %{buildroot}%{_docdir}/%{name}/\n%files\n%{_bindir}/foo\n%{_docdir}/%{name}/\n",
        );
        assert!(has(&prep, "no-license-file-in-spec"), "results: {prep:?}");
        // Other tools and obscured command positions do not count.
        for line in [
            "rsync -a COPYING %{buildroot}%{_docdir}/%{name}/",
            "mv COPYING %{buildroot}%{_docdir}/%{name}/",
            "INSTALLED=$(cp COPYING %{buildroot}%{_docdir}/%{name}/)",
            "$CP COPYING %{buildroot}%{_docdir}/%{name}/",
        ] {
            let results = run(line);
            assert!(
                has(&results, "no-license-file-in-spec"),
                "line {line}: {results:?}"
            );
        }
        // `install -d` creates a directory; it copies no file, even
        // when a directory argument carries a licence stem.
        let mkdir = run("install -d COPYING %{buildroot}%{_docdir}/%{name}/");
        assert!(has(&mkdir, "no-license-file-in-spec"), "results: {mkdir:?}");
        // A flag value carrying a licence stem is the flag's value,
        // not a source.
        let flag_value = run("install -m COPYING README %{buildroot}%{_docdir}/%{name}/");
        assert!(
            has(&flag_value, "no-license-file-in-spec"),
            "results: {flag_value:?}"
        );
    }

    #[test]
    fn no_license_file_install_copy_hardening_873() {
        let hdr = "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n";
        let files = "%files\n%{_bindir}/foo\n%{_docdir}/%{name}/\n";
        let run = |install: &str| run_mini(&format!("{hdr}%install\n{install}\n{files}"));
        for line in [
            // Every qualifying copy on the line is recorded: the
            // shipped second destination anchors even though the
            // first copy names an unshipped docdir.
            "cp COPYING %{buildroot}%{_docdir}/other/; cp COPYING %{buildroot}%{_docdir}/%{name}/",
            // A command after a pipe is at command position.
            "echo done | cp COPYING %{buildroot}%{_docdir}/%{name}/",
            // A redirection and its target are not arguments.
            "cp COPYING %{buildroot}%{_docdir}/%{name}/ > /dev/null 2>&1",
            // Quoted tokens name the same paths.
            "cp \"COPYING\" \"%{buildroot}%{_docdir}/%{name}/\"",
            // An environment assignment precedes the command.
            "LC_ALL=C install -m 644 COPYING %{buildroot}%{_docdir}/%{name}",
            // An absolute tool path qualifies by its basename.
            "/usr/bin/install -m 644 COPYING %{buildroot}%{_docdir}/%{name}",
            // The unbraced buildroot spelling.
            "cp COPYING %buildroot%{_docdir}/%{name}/",
            // The glued target-directory form names the destination.
            "install --target-directory=%{buildroot}%{_docdir}/%{name} COPYING",
            // A bundled flag's value is the following token: `644`
            // is the mode, `COPYING` a source.
            "install -pm 644 COPYING %{buildroot}%{_docdir}/%{name}",
            // A `#` glued to a word is no comment: the line after a
            // `${var#pattern}` expansion still counts in full.
            "D=${DOCROOT#prefix} cp COPYING %{buildroot}%{_docdir}/%{name}/",
            // A `-d` operand after `--` is a file operand, not the
            // directory-creation flag.
            "install -- -d COPYING %{buildroot}%{_docdir}/%{name}",
        ] {
            let results = run(line);
            assert!(
                !has(&results, "no-license-file-in-spec"),
                "line {line}: {results:?}"
            );
        }
        // A backslash continuation joins the command's lines.
        let joined = run("install -m 644 COPYING \\\n        %{buildroot}%{_docdir}/%{name}");
        assert!(
            !has(&joined, "no-license-file-in-spec"),
            "results: {joined:?}"
        );
        // The anchor walks every ancestor of the destination.
        let deep = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%install\ncp COPYING %{buildroot}%{_docdir}/%{name}/deep/\n%files\n%{_bindir}/foo\n%{_docdir}/\n",
        );
        assert!(!has(&deep, "no-license-file-in-spec"), "results: {deep:?}");
        // The literal docdir path names the docdir too.
        let literal = run_mini(
            "Name: foo\nLicense:        MIT\nSource:         foo-1.0.tar.gz\n%install\ncp COPYING %{buildroot}/usr/share/doc/%{name}/\n%files\n%{_bindir}/foo\n/usr/share/doc/%{name}/\n",
        );
        assert!(
            !has(&literal, "no-license-file-in-spec"),
            "results: {literal:?}"
        );
        for line in [
            // A destination without the buildroot names the build
            // host's docdir, not the packaged copy.
            "cp COPYING %{_docdir}/%{name}/",
            // A bundled flag ending the bundle takes the next token
            // as its value: `COPYING` here is the mode, no source
            // remains.
            "install -pm COPYING %{buildroot}%{_docdir}/%{name}",
        ] {
            let results = run(line);
            assert!(
                has(&results, "no-license-file-in-spec"),
                "line {line}: {results:?}"
            );
        }
        // The destination named only by lines that ship nothing does
        // not anchor the copy.
        for files_section in [
            // A `%dir` entry ships the directory alone, not the
            // files copied into it.
            "%files\n%{_bindir}/foo\n%dir %{_docdir}/%{name}\n",
            // A trailing comment names nothing shipped.
            "%files\n%{_bindir}/foo # %{_docdir}/%{name}\n",
            // `%docdir` declares the directory; it ships nothing.
            "%files\n%{_bindir}/foo\n%docdir %{_docdir}/%{name}\n",
            // `%defattr` sets attributes for the entries that
            // follow; its own tokens ship nothing.
            "%files\n%{_bindir}/foo\n%defattr(-,root,root,-) %{_docdir}/%{name}\n",
            // A conditional guards entries; its own tokens ship
            // nothing.
            "%files\n%{_bindir}/foo\n%if %{_docdir}/%{name}\n%endif\n",
        ] {
            let results = run_mini(&format!(
                "{hdr}%install\ncp COPYING %{{buildroot}}%{{_docdir}}/%{{name}}/\n{files_section}"
            ));
            assert!(
                has(&results, "no-license-file-in-spec"),
                "files {files_section}: {results:?}"
            );
        }
    }

    #[test]
    fn make_check_outside_check_section_ref205() {
        // Fires in %build...
        let outside = run_mini("Name: foo\n%build\nmake check\n");
        let lines = lines_for(&outside, "make-check-outside-check-section");
        assert_eq!(lines.len(), 1, "results: {outside:?}");
        assert!(
            lines[0].contains("W: make-check-outside-check-section"),
            "line: {}",
            lines[0]
        );
        // ...but not inside %check, and not when absent.
        let inside = run_mini("Name: foo\n%check\nmake check\n");
        assert!(
            !has(&inside, "make-check-outside-check-section"),
            "results: {inside:?}"
        );
        let absent = run_mini("Name: foo\n%build\nmake\n");
        assert!(
            !has(&absent, "make-check-outside-check-section"),
            "results: {absent:?}"
        );
    }

    #[test]
    fn dead_configure_flag_fires_1654() {
        for spec in [
            "Name: foo\n%build\n%configure --with-largefile\n",
            "Name: foo\n%build\n%configure --enable-dependency-tracking\n",
            "Name: foo\n%build\n./configure --with-largefile\n",
            // A backslash-continued argument line still fires.
            "Name: foo\n%build\n%configure \\\n  --with-largefile\n",
        ] {
            let results = run_mini(spec);
            let found = lines_for(&results, "dead-configure-flag");
            assert_eq!(found.len(), 1, "must fire for {spec:?}: {results:?}");
            assert!(
                found[0].contains("W: dead-configure-flag"),
                "line: {}",
                found[0]
            );
        }
        // The detail names the flag.
        let results = run_mini("Name: foo\n%build\n%configure --with-largefile\n");
        let found = lines_for(&results, "dead-configure-flag");
        assert!(found[0].contains("--with-largefile"), "line: {}", found[0]);
    }

    #[test]
    fn dead_configure_flag_quiet_cases_1654() {
        // The live counterparts, a longer option, a commented-out
        // line, the flag in another section, and a %configure call
        // without dead flags all stay quiet.
        for spec in [
            "Name: foo\n%build\n%configure --disable-dependency-tracking\n",
            "Name: foo\n%build\n%configure --without-largefile\n",
            "Name: foo\n%build\n%configure --with-largefile-support\n",
            "Name: foo\n%build\n# %configure --with-largefile\n",
            "Name: foo\n%check\n./configure --with-largefile\n",
            "Name: foo\n%build\n%configure --prefix=%{_prefix}\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "dead-configure-flag"),
                "must stay silent for {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn dead_configure_flag_has_description() {
        let config = config_mini();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        SpecCheck::register_error_details(&config, &mut out);
        let text = out.get_description("dead-configure-flag", &config);
        // The staged TOML text keeps its line breaks; normalize them
        // before matching phrases.
        let flat = text.replace('\n', " ");
        assert!(
            flat.contains("no-ops") && flat.contains("Drop them"),
            "description: {text:?}"
        );
    }

    #[test]
    fn manual_strip_in_install_1650() {
        // Fires: a bare strip of an installed binary in %install.
        let fired = run_mini("Name: foo\n%install\nstrip %{buildroot}%{_bindir}/foo\n");
        let lines = lines_for(&fired, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {fired:?}");
        assert!(
            lines[0].contains("W: manual-strip-in-install"),
            "line: {}",
            lines[0]
        );
        // Fires: absolute path, the %{__strip} macro form, and no
        // file argument at all (cyrus-sasl: a bare /usr/bin/strip
        // dumped its usage and broke the build).
        for cmd in [
            "/usr/bin/strip %{buildroot}%{_bindir}/foo",
            "%{__strip} %{buildroot}%{_bindir}/foo",
            "/usr/bin/strip",
            "llvm-strip %{buildroot}%{_bindir}/foo",
            "eu-strip %{buildroot}%{_bindir}/foo",
            "/usr/bin/llvm-strip %{buildroot}%{_bindir}/foo",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
        // Fires: options that still strip the file in place, a strip
        // after &&, and two strips on one line (one finding).
        for cmd in [
            "strip -s %{buildroot}%{_bindir}/foo",
            "strip -g %{buildroot}%{_bindir}/foo",
            "strip --strip-unneeded %{buildroot}%{_bindir}/foo",
            "strip --only-keep-debug %{buildroot}%{_bindir}/foo",
            "strip --only-keep-debug %{buildroot}%{_bindir}/foo.debug %{buildroot}%{_bindir}/foo",
            "%make_install && strip %{buildroot}%{_bindir}/foo",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
        let twice = run_mini(
            "Name: foo\n%install\nstrip %{buildroot}%{_bindir}/a; strip %{buildroot}%{_bindir}/b\n",
        );
        assert_eq!(
            lines_for(&twice, "manual-strip-in-install").len(),
            1,
            "results: {twice:?}"
        );
        // Fires: a strip as an `if` condition runs unconditionally,
        // and a strip after the closing `fi` on the same line.
        let cond_run = run_mini(
            "Name: foo\n%install\nif strip %{buildroot}%{_bindir}/foo; then echo ok; fi\n",
        );
        assert!(
            has(&cond_run, "manual-strip-in-install"),
            "results: {cond_run:?}"
        );
        let after_fi = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then echo hi; fi; strip %{buildroot}%{_bindir}/foo\n",
        );
        assert!(
            has(&after_fi, "manual-strip-in-install"),
            "results: {after_fi:?}"
        );
        // Quiet: an `if` sharing its statement with `do`/`then`/
        // `else` still opens an arm -- a strip inside it is
        // conditional, not a manual strip.
        for line in [
            "for f in a b; do if [ -f \"$f\" ]; then strip %{buildroot}%{_bindir}/foo; fi; done",
            "if [ -f a ]; then if [ -f b ]; then strip %{buildroot}%{_bindir}/foo; fi; fi",
            "if [ -f a ]; then echo a; else if [ -f b ]; then strip %{buildroot}%{_bindir}/foo; fi; fi",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{line}\n"));
            assert!(
                !has(&results, "manual-strip-in-install"),
                "{line}: {results:?}"
            );
        }
        // Quiet: the same `do if` arm split across lines -- the
        // strip on the middle line sits inside the arm. The `if`
        // sharing its statement with `do` opens the arm depth, so
        // the strip on the next line stays quiet.
        let do_if_multi = run_mini(
            "Name: foo\n%install\nfor f in a b; do if [ -f \"$f\" ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi; done\n",
        );
        assert!(
            !has(&do_if_multi, "manual-strip-in-install"),
            "results: {do_if_multi:?}"
        );
        // Fires: the depth recovers after the arm closes, and a strip
        // in a `do if` condition runs unconditionally.
        for line in [
            "for f in a b; do if [ -f \"$f\" ]; then echo x; fi; strip %{buildroot}%{_bindir}/foo; done",
            "for f in a b; do if strip %{buildroot}%{_bindir}/foo; then echo x; fi; done",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{line}\n"));
            assert!(
                has(&results, "manual-strip-in-install"),
                "{line}: {results:?}"
            );
        }
        // Quiet: outside %install.
        for sec in ["%prep", "%build", "%check", "%post"] {
            let results = run_mini(&format!(
                "Name: foo\n{sec}\nstrip %{{buildroot}}%{{_bindir}}/foo\n"
            ));
            assert!(
                !has(&results, "manual-strip-in-install"),
                "{sec}: {results:?}"
            );
        }
        // Quiet: inside an rpm conditional.
        let rpm_cond = run_mini(
            "Name: foo\n%install\n%ifarch x86_64\nstrip %{buildroot}%{_bindir}/foo\n%endif\n",
        );
        assert!(
            !has(&rpm_cond, "manual-strip-in-install"),
            "results: {rpm_cond:?}"
        );
        // Quiet: a shell conditional arm, on one line and across lines.
        let shell_one = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then strip %{buildroot}%{_bindir}/foo; fi\n",
        );
        assert!(
            !has(&shell_one, "manual-strip-in-install"),
            "results: {shell_one:?}"
        );
        let shell_multi = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi\n",
        );
        assert!(
            !has(&shell_multi, "manual-strip-in-install"),
            "results: {shell_multi:?}"
        );
        // Quiet: invocations that strip nothing in place --
        // -o/--output-file writes the stripped copy elsewhere, and
        // --version only reports. `--only-keep-debug` on its own
        // still strips in place; it only stays quiet combined
        // with -o, which writes elsewhere.
        for cmd in [
            "strip -o /tmp/foo.stripped %{buildroot}%{_bindir}/foo",
            "strip --output-file=/tmp/foo.stripped %{buildroot}%{_bindir}/foo",
            "strip --only-keep-debug -o /tmp/foo.dbg %{buildroot}%{_bindir}/foo",
            "strip --version",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                !has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
        // Quiet: a comment, prose mentioning strip, and other
        // commands (`strip-nondeterminism` is a different command;
        // `llvm-strip` fires now -- see the fires list above).
        for text in [
            "Name: foo\n%install\n# strip %{buildroot}%{_bindir}/foo\n",
            "Name: foo\n%install\necho strip the binaries\n",
            "Name: foo\n%install\nstrip-nondeterminism %{buildroot}%{_bindir}/foo\n",
        ] {
            let results = run_mini(text);
            assert!(
                !has(&results, "manual-strip-in-install"),
                "{text}: {results:?}"
            );
        }
        // Quiet: a strip in a here-document body is content, not a
        // command -- and the strip after the terminator still fires.
        let heredoc = run_mini(
            "Name: foo\n%install\ncat > README <<EOF\nstrip the paint\nEOF\nstrip %{buildroot}%{_bindir}/foo\n",
        );
        assert_eq!(
            lines_for(&heredoc, "manual-strip-in-install").len(),
            1,
            "results: {heredoc:?}"
        );
    }
    #[test]
    fn manual_strip_in_install_1669() {
        // #1669 item 1: strips away from command position fire.
        for cmd in [
            "find %{buildroot}%{_bindir} -type f -exec strip {} \\;",
            "find %{buildroot}%{_bindir} -type f -execdir strip {} \\;",
            "find . -type f -exec strip {} +",
            "echo %{buildroot}%{_bindir}/foo | xargs strip",
            "echo %{buildroot}%{_bindir}/foo | xargs -0 strip",
            "echo %{buildroot}%{_bindir}/foo | xargs -I {} strip {}",
            "echo %{buildroot}%{_bindir}/foo | xargs -n 1 strip",
            "llvm-strip %{buildroot}%{_bindir}/foo",
            "eu-strip %{buildroot}%{_bindir}/foo",
            "x=$(strip %{buildroot}%{_bindir}/foo)",
            "x=`strip %{buildroot}%{_bindir}/foo`",
            "command strip %{buildroot}%{_bindir}/foo",
            "while strip %{buildroot}%{_bindir}/foo; do echo; done",
            "until strip %{buildroot}%{_bindir}/foo; do echo; done",
            "env -i strip %{buildroot}%{_bindir}/foo",
            "env -u FOO strip %{buildroot}%{_bindir}/foo",
            "env --ignore-environment strip %{buildroot}%{_bindir}/foo",
            "env FOO=bar strip %{buildroot}%{_bindir}/foo",
            "if $(strip %{buildroot}%{_bindir}/foo); then echo; fi",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
        // ... and their redirecting / non-strip counterparts stay quiet.
        for cmd in [
            "find . -type f -exec strip -o /tmp/x {} \\;",
            "find . -type f -exec echo strip {} \\;",
            "echo foo | xargs echo strip",
            "echo foo | xargs strip -o /tmp/x",
            "x=$(strip -o /tmp/x %{buildroot}%{_bindir}/foo)",
            "command -v strip",
            "strip-nondeterminism %{buildroot}%{_bindir}/foo",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                !has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
        // #1669 item 2: a `strip \` whose redirect option is on the
        // next line is one logical line, and stays quiet.
        let continued_quiet =
            run_mini("Name: foo\n%install\nstrip \\\n-o /tmp/x %{buildroot}%{_bindir}/foo\n");
        assert!(
            !has(&continued_quiet, "manual-strip-in-install"),
            "results: {continued_quiet:?}"
        );
        // ... while a continued strip with no redirect still fires,
        // once for the logical line.
        let continued_fires =
            run_mini("Name: foo\n%install\nstrip \\\n%{buildroot}%{_bindir}/foo\n");
        assert_eq!(
            lines_for(&continued_fires, "manual-strip-in-install").len(),
            1,
            "results: {continued_fires:?}"
        );
        // Two trailing backslashes are an escaped backslash, not a
        // continuation: the line is complete and fires.
        let escaped = run_mini("Name: foo\n%install\nstrip %{buildroot}%{_bindir}/foo \\\\\n");
        assert!(
            has(&escaped, "manual-strip-in-install"),
            "results: {escaped:?}"
        );
        // A continuation left open at a section end is scanned
        // rather than dropped.
        let section_end = run_mini(
            "Name: foo\n%install\nstrip %{buildroot}%{_bindir}/foo \\\n%files\n%{_bindir}/foo\n",
        );
        assert_eq!(
            lines_for(&section_end, "manual-strip-in-install").len(),
            1,
            "results: {section_end:?}"
        );
        // #1669 item 3: abbreviations unique among the quiet
        // long options stay quiet; other prefixes still fire.
        for cmd in [
            "strip --out /tmp/x %{buildroot}%{_bindir}/foo",
            "strip --o /tmp/x %{buildroot}%{_bindir}/foo",
            "strip --vers",
            "strip --h",
            "strip --inf",
            "strip --output-file /tmp/x %{buildroot}%{_bindir}/foo",
            "strip --output-fi /tmp/x %{buildroot}%{_bindir}/foo",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                !has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
        for cmd in [
            "strip --s %{buildroot}%{_bindir}/foo",
            "strip --str %{buildroot}%{_bindir}/foo",
            "strip --output-format=elf64-x86-64 %{buildroot}%{_bindir}/foo",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
        // #1669 item 4: the dead `Conditional` variant is gone --
        // a `then`-led strip is a manual strip as far as the
        // helper is concerned; conditional arms stay quiet via
        // the caller's depth, pinned by the `then` cases in
        // `manual_strip_in_install_1650`.
        assert_eq!(
            strip_use_of("then strip %{buildroot}%{_bindir}/foo"),
            Some(StripUse::Manual)
        );
        assert_eq!(
            strip_use_of("else strip %{buildroot}%{_bindir}/foo"),
            Some(StripUse::Manual)
        );
        // #1669 item 5: one line can open several heredocs; a
        // strip in the second body is content too.
        let two_heredocs = run_mini(
            "Name: foo\n%install\ncat <<A <<B\nstrip a\nA\nstrip b\nB\nstrip %{buildroot}%{_bindir}/foo\n",
        );
        assert_eq!(
            lines_for(&two_heredocs, "manual-strip-in-install").len(),
            1,
            "results: {two_heredocs:?}"
        );
        // #1669 item 6: a shell `if` opened inside an rpm
        // conditional and closed outside it still covers the
        // strip between the `%endif` and the `fi`.
        let if_across_cond = run_mini(
            "Name: foo\n%install\n%ifarch x86_64\nif [ -f x ]; then\n%endif\nstrip %{buildroot}%{_bindir}/foo\nfi\n",
        );
        assert!(
            !has(&if_across_cond, "manual-strip-in-install"),
            "results: {if_across_cond:?}"
        );
        // ... and the strip after the `fi` still fires.
        let after_fi_across_cond = run_mini(
            "Name: foo\n%install\n%ifarch x86_64\nif [ -f x ]; then\n%endif\nfi\nstrip %{buildroot}%{_bindir}/foo\n",
        );
        assert!(
            has(&after_fi_across_cond, "manual-strip-in-install"),
            "results: {after_fi_across_cond:?}"
        );
        // #1669 item 7 is pinned by the `env -i` / `env -u`
        // cases above.
    }

    /// #1695: five manual-strip defects, each pinned here.
    #[test]
    fn manual_strip_in_install_1695() {
        // `xargs` value-taking options -- a required
        // value (`--process-slot-var`) must be consumed, while
        // optional-value longs (`--replace`, `--eof`) never take
        // a separate word (GNU xargs: short `-I`/`-E` consume
        // one, the long optional forms do not).
        for cmd in [
            "echo x | xargs --process-slot-var VAR strip f",
            "echo x | xargs --process-slot-var=VAR strip f",
            "echo x | xargs --replace strip f",
            "echo x | xargs --replace={} strip f",
            "echo x | xargs --eof strip f",
            "echo x | xargs --eof=_ strip f",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
        // A continuation left open at a section end
        // fires at the strip line, not the next section's body
        // line -- and is not dropped when the header is the last
        // line, or when an rpm conditional opens the next section.
        let section_end = run_mini("Name: foo\n%install\nstrip f \\\n%files\n%{_bindir}/foo\n");
        let lines = lines_for(&section_end, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {section_end:?}");
        assert!(lines[0].starts_with("test.spec:3:"), "line: {}", lines[0]);
        // ... and a join left open at the end of the file (no
        // header at all) is scanned at EOF, not dropped.
        let eof_open = run_mini("Name: foo\n%install\nstrip f \\\n");
        let lines = lines_for(&eof_open, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {eof_open:?}");
        assert!(lines[0].starts_with("test.spec:3:"), "line: {}", lines[0]);
        let header_last = run_mini("Name: foo\n%install\nstrip f \\\n%files\n");
        let lines = lines_for(&header_last, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {header_last:?}");
        assert!(lines[0].starts_with("test.spec:3:"), "line: {}", lines[0]);
        let cond_opens =
            run_mini("Name: foo\n%install\nstrip f \\\n%if 0\n%files\n%{_bindir}/foo\n%endif\n");
        let lines = lines_for(&cond_opens, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {cond_opens:?}");
        assert!(lines[0].starts_with("test.spec:3:"), "line: {}", lines[0]);
        // A `<<<` herestring opens no heredoc, so
        // the strips after it still fire.
        let herestring = run_mini(
            "Name: foo\n%install\ncat <<< word\nstrip %{buildroot}%{_bindir}/a\nstrip %{buildroot}%{_bindir}/b\n",
        );
        assert_eq!(
            lines_for(&herestring, "manual-strip-in-install").len(),
            2,
            "results: {herestring:?}"
        );
        assert_eq!(heredoc_delimiter("cat <<< word"), None);
        assert!(heredoc_delimiters("cat <<< word").is_empty());
        // A continued strip fires at its first line.
        let continued = run_mini("Name: foo\n%install\nstrip \\\nfoo\n");
        let lines = lines_for(&continued, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {continued:?}");
        assert!(lines[0].starts_with("test.spec:3:"), "line: {}", lines[0]);
        // `env` value-taking options -- the argv0
        // value is consumed, so `strip` is the command. The
        // signal options take an OPTIONAL value
        // (`--block-signal[=SIG]`), so the bare form never
        // consumes the next word: `env --block-signal strip f`
        // runs strip, while `env --block-signal PIPE strip f`
        // runs PIPE.
        for cmd in [
            "env --block-signal strip f",
            "env --default-signal strip f",
            "env --block-signal=PIPE strip f",
            "env --default-signal=PIPE strip f",
            "env -a foo strip f",
            "env --argv0 foo strip f",
            "env --argv0=foo strip f",
            // `-C`/`--chdir` and `-S`/
            // `--split-string` take required values, so their
            // value word is consumed too.
            "env -C /tmp strip f",
            "env --chdir=/tmp strip f",
            "env -S 'VAR=x' strip f",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
        // ... while a signal value written as a separate word
        // is the command, not the option's value: `env` runs
        // it, so no strip fires.
        for cmd in [
            "env --block-signal PIPE strip f",
            "env --default-signal PIPE strip f",
        ] {
            let results = run_mini(&format!("Name: foo\n%install\n{cmd}\n"));
            assert!(
                !has(&results, "manual-strip-in-install"),
                "{cmd}: {results:?}"
            );
        }
    }

    #[test]
    fn manual_strip_in_install_subshell_paren_1675() {
        // #1675: a subshell `if` split across lines -- the arm strip
        // stays quiet, the unconditional strip after the subshell
        // still fires (exactly one finding, the trailing strip).
        let subshell_if = run_mini(
            "Name: foo\n%install\n( if [ -f x ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi )\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&subshell_if, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {subshell_if:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // Quiet: the same subshell `if` with no trailing strip.
        let subshell_if_only = run_mini(
            "Name: foo\n%install\n( if [ -f x ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi )\n",
        );
        assert!(
            !has(&subshell_if_only, "manual-strip-in-install"),
            "results: {subshell_if_only:?}"
        );
        // Fires: the `fi` and the `)` on separate lines -- the arm
        // strip stays quiet, the strip after the subshell fires.
        let subshell_fi_split = run_mini(
            "Name: foo\n%install\n( if [ -f x ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi\n)\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        assert_eq!(
            lines_for(&subshell_fi_split, "manual-strip-in-install").len(),
            1,
            "results: {subshell_fi_split:?}"
        );
        // #1675: an outer `if` plus a subshell `fi` across lines --
        // the `fi` inside the parens must not close the outer `if`,
        // so the strip in the outer arm stays quiet.
        let outer_if_subshell_fi = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then\n( echo hi\nfi )\nstrip %{buildroot}%{_bindir}/foo\nfi\n",
        );
        assert!(
            !has(&outer_if_subshell_fi, "manual-strip-in-install"),
            "results: {outer_if_subshell_fi:?}"
        );
        // Fires: the depth recovers once the outer `fi` closes, and
        // the strip after it fires.
        let outer_if_recovery = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then\n( echo hi\nfi )\nstrip %{buildroot}%{_bindir}/foo\nfi\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&outer_if_recovery, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {outer_if_recovery:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // Quiet: an outer `if` holding a subshell `case` -- the `)`
        // ending a case pattern must not drain the carried paren
        // depth, so the subshell's `fi` must not close the outer
        // `if` and the strip in the outer arm stays quiet.
        let subshell_case = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then\n( if [ -f y ]; then\ncase $x in\n*) echo hi ;;\nesac\nstrip %{buildroot}%{_bindir}/foo\nfi )\nstrip %{buildroot}%{_bindir}/bar\nfi\n",
        );
        assert!(
            !has(&subshell_case, "manual-strip-in-install"),
            "results: {subshell_case:?}"
        );
        // Quiet: an outer `if` holding a subshell `if` -- the strip
        // in the inner arm stays quiet, the strip after both close
        // fires.
        let nested = run_mini(
            "Name: foo\n%install\nif [ -f a ]; then\n( if [ -f b ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi )\nfi\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        assert_eq!(
            lines_for(&nested, "manual-strip-in-install").len(),
            1,
            "results: {nested:?}"
        );
        // Fires: a strip in a subshell with no `if` still fires --
        // one line, and split across lines with the `)` closing it.
        for spec in [
            "Name: foo\n%install\n( strip %{buildroot}%{_bindir}/foo )\n",
            "Name: foo\n%install\n( echo hi\nstrip %{buildroot}%{_bindir}/foo )\n",
        ] {
            let results = run_mini(spec);
            assert!(
                has(&results, "manual-strip-in-install"),
                "{spec}: {results:?}"
            );
        }
        // #1696: a strip on its own line inside a
        // plain subshell still fires -- only an `if` arm stays
        // quiet, not the parens themselves.
        let plain_subshell_own_line =
            run_mini("Name: foo\n%install\n( echo hi\nstrip %{buildroot}%{_bindir}/foo\n)\n");
        assert_eq!(
            lines_for(&plain_subshell_own_line, "manual-strip-in-install").len(),
            1,
            "results: {plain_subshell_own_line:?}"
        );
        // #1696: a `)` closing a prior-line subshell
        // must not swallow a top-level `if` on the same line --
        // the arm strip stays quiet.
        for spec in [
            "Name: foo\n%install\n( echo hi\n) if [ -f x ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi\n",
            "Name: foo\n%install\n( echo hi\n) ; if [ -f x ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "manual-strip-in-install"),
                "{spec}: {results:?}"
            );
        }
        // #1696: the `fi` and the `)` sharing a line
        // with a trailing strip must not swallow it -- the arm
        // strip stays quiet, the unconditional strip after the
        // subshell fires (exactly one finding, the trailing
        // strip).
        let fi_close_trailing = run_mini(
            "Name: foo\n%install\n( if [ -f x ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi ); strip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&fi_close_trailing, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {fi_close_trailing:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // Same, with the `if` and its arm strip sharing a line
        // -- the `fi` still closes the subshell `if`, so the
        // trailing strip fires. The `if` and the `fi` are judged
        // at their own statements' entry depths. A whole subshell
        // `if` on one line cannot pin
        // this -- the `if` and `fi` pair up within one statement
        // and the entry-depth distinction washes out.
        let fi_close_trailing_if_line = run_mini(
            "Name: foo\n%install\n( if [ -f x ]; then strip %{buildroot}%{_bindir}/foo\nfi ); strip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&fi_close_trailing_if_line, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {fi_close_trailing_if_line:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // #1696: a nested `case` sharing the outer
        // pattern line still opens tracking -- its pattern `)`
        // must not drain the paren depth, so the subshell's `fi`
        // must not close the outer `if` and the strip in the
        // outer arm stays quiet.
        let nested_case_same_line = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then\n( if [ -f y ]; then\ncase $a in\n*) case $b in\n*) echo hi ;;\nesac ;;\nesac\nstrip %{buildroot}%{_bindir}/foo\nfi )\nstrip %{buildroot}%{_bindir}/bar\nfi\n",
        );
        assert!(
            !has(&nested_case_same_line, "manual-strip-in-install"),
            "results: {nested_case_same_line:?}"
        );
        // #1696 guards: a subshell `if` buried after
        // a `;` still opens its arm -- the strip before it fires,
        // the arm strip stays quiet.
        let buried_if = run_mini(
            "Name: foo\n%install\n( strip %{buildroot}%{_bindir}/foo; if [ -f x ]; then\nstrip %{buildroot}%{_bindir}/bar\nfi )\n",
        );
        let lines = lines_for(&buried_if, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {buried_if:?}");
        assert!(lines[0].contains("/foo"), "line: {}", lines[0]);
        // A `case` with two patterns inside a subshell -- the
        // second pattern `)` must not drain the paren depth even
        // though the `;;` ending the first arm is cut away by the
        // statement split.
        let two_pattern_subshell_case = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then\n( if [ -f y ]; then\ncase $a in\n*) echo hi ;;\n*) echo bye ;;\nesac\nstrip %{buildroot}%{_bindir}/foo\nfi )\nstrip %{buildroot}%{_bindir}/bar\nfi\n",
        );
        assert!(
            !has(&two_pattern_subshell_case, "manual-strip-in-install"),
            "results: {two_pattern_subshell_case:?}"
        );
        // A strip after another command in a `case` arm stays
        // quiet -- the arm runs only when its pattern matches --
        // while the strip after the subshell still fires.
        let case_arm_strip = run_mini(
            "Name: foo\n%install\n( case $a in\n*) echo hi; strip %{buildroot}%{_bindir}/foo ;;\nesac )\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&case_arm_strip, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {case_arm_strip:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // #1696: a nested `case` must not lose the
        // outer arm state -- the inner `esac` clears only the
        // inner level, so the outer-arm strip stays quiet and the
        // strip after the outer `esac` fires.
        let nested_case_outer_arm = run_mini(
            "Name: foo\n%install\ncase $a in\n*) echo hi\ncase $b in *) echo inner;; esac\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&nested_case_outer_arm, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {nested_case_outer_arm:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // #1696: a `case` buried after a `;` in the
        // same statement still opens a pattern list -- its pattern
        // `)` must not drain the paren depth, so the subshell's
        // `fi` must not close the outer `if` and the strips in
        // the outer arm stay quiet.
        let buried_case_semi = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then\n( if [ -f y ]; then\necho hi; case $a in\n*) echo hi ;;\nesac\nstrip %{buildroot}%{_bindir}/foo\nfi )\nstrip %{buildroot}%{_bindir}/bar\nfi\n",
        );
        assert!(
            !has(&buried_case_semi, "manual-strip-in-install"),
            "results: {buried_case_semi:?}"
        );
        // #1696: a keyword glued to a `;` (`;if`)
        // opens the arm like the spaced `; if` does -- the arm
        // strip stays quiet.
        let glued_semi_if = run_mini(
            "Name: foo\n%install\n( echo hi;if [ -f x ]; then\nstrip %{buildroot}%{_bindir}/foo\nfi )\n",
        );
        assert!(
            !has(&glued_semi_if, "manual-strip-in-install"),
            "results: {glued_semi_if:?}"
        );
    }

    #[test]
    fn manual_strip_paren_case_pattern_1675() {
        // #1675: a parenthesised case pattern `(foo)` must open the
        // arm like `*)` does -- the arm strip on its own line
        // stays quiet, the strip after the case fires. The strip
        // shares no statement with the pattern, so it is judged
        // under the arm state the pattern opened; a strip buried
        // in the pattern's own statement is never judged and
        // cannot pin the arm.
        let paren_pat = run_mini(
            "Name: foo\n%install\ncase $a in\n(foo)\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&paren_pat, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {paren_pat:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // Same inside a subshell, where the pattern `)` must also
        // not drain the carried paren depth -- the arm strip
        // stays quiet and the strip after the subshell fires.
        let paren_pat_sub = run_mini(
            "Name: foo\n%install\n( case $a in\n(foo)\nstrip %{buildroot}%{_bindir}/foo ;;\nesac )\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&paren_pat_sub, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {paren_pat_sub:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // A strip AFTER the parenthesised pattern, on its own line,
        // must stay quiet like the `*)` arm strip does -- it runs
        // only when the pattern matches.
        let paren_arm_own_line = run_mini(
            "Name: foo\n%install\ncase $a in\n(foo) echo hi\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&paren_arm_own_line, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {paren_arm_own_line:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // Same, with the strip after a `;` on the pattern line.
        let paren_arm_semi = run_mini(
            "Name: foo\n%install\ncase $a in\n(foo) echo hi; strip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&paren_arm_semi, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {paren_arm_semi:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // Control: the `*)` arm strip on its own line stays quiet.
        let star_arm_own_line = run_mini(
            "Name: foo\n%install\ncase $a in\n*) echo hi\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&star_arm_own_line, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {star_arm_own_line:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // #1696: a `case` with its patterns and a
        // trailing strip on one line -- the trailing unconditional
        // strip still fires (the pattern `)` must not drive the
        // statement splitter's depth below zero).
        let one_line_case_trailing = run_mini(
            "Name: foo\n%install\ncase $a in *) echo hi;; esac; strip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&one_line_case_trailing, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {one_line_case_trailing:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // #1696: a strip sharing its statement with
        // a trailing `;;` is judged under the arm state on entry
        // -- it stays quiet, and the strip after the case fires.
        let arm_strip_trailing_semi = run_mini(
            "Name: foo\n%install\n( case $a in\n*) echo hi\nstrip %{buildroot}%{_bindir}/foo ;;\nesac )\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&arm_strip_trailing_semi, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {arm_strip_trailing_semi:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // #1696: a `$(` command substitution at
        // pattern position is not a `(foo)` pattern opener -- its
        // `)` balances it, so the outer-arm strip stays quiet.
        let subst_pat = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then\n( if [ -f y ]; then\ncase $z in\n$(echo a)) echo hi ;;\nesac\nstrip %{buildroot}%{_bindir}/foo\nfi )\nstrip %{buildroot}%{_bindir}/bar\nfi\n",
        );
        assert!(
            !has(&subst_pat, "manual-strip-in-install"),
            "results: {subst_pat:?}"
        );
        // #1696: an `if)` word at pattern position is
        // a case pattern, not an `if` keyword -- the trailing
        // unconditional strip still fires.
        let if_pat = run_mini(
            "Name: foo\n%install\ncase $x in\nif) echo hi\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&if_pat, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {if_pat:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
    }

    #[test]
    fn manual_strip_1699() {
        // #1699 MEDIUM: nested `case` on the outer pattern line --
        // the inner `esac` must restore the outer ARM state, so the
        // strip in the outer arm stays quiet; only the trailing
        // strip fires.
        let nested_pattern_line = run_mini(
            "Name: foo\n%install\ncase $a in\n*) case $b in\n*) echo inner ;;\nesac\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&nested_pattern_line, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {nested_pattern_line:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // #1699 LOW: a subshell ending with `esac)` -- the `)`
        // closes the subshell, so the `fi` closes the top-level
        // `if` and the trailing strip fires.
        let esac_glued_close = run_mini(
            "Name: foo\n%install\nif [ -f x ]; then\n( case $a in\n*) case $b in\n*) echo hi ;;\nesac)\nesac\nfi\nstrip %{buildroot}%{_bindir}/foo\n",
        );
        let lines = lines_for(&esac_glued_close, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {esac_glued_close:?}");
        assert!(lines[0].contains("/foo"), "line: {}", lines[0]);
        // #1699 LOW: an `esac` inside `$(...)` is not the outer
        // case's close -- the arm strip on the next line stays
        // quiet and only the strip after the outer `esac` fires.
        let esac_in_subst = run_mini(
            "Name: foo\n%install\ncase $a in\n*) echo $(esac)\nstrip %{buildroot}%{_bindir}/foo\n;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&esac_in_subst, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {esac_in_subst:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
    }

    #[test]
    fn manual_strip_1702() {
        // #1702: a `case` inside `$(...)` in an outer arm -- the
        // inner pattern `)` must not pop the substitution kind,
        // the inner `esac` must not close the outer case, and the
        // `)` closing the substitution must not drain the carried
        // paren depth. Only the strip after the outer `esac` fires.
        let case_in_subst = run_mini(
            "Name: foo\n%install\ncase $a in\n*) x=$(case $b in *) echo inner ;; esac)\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&case_in_subst, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {case_in_subst:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // Same shape inside a subshell, where the carried paren
        // depth must survive the substitution close -- the arm
        // strip stays quiet and the strip after the subshell fires.
        let case_in_subst_sub = run_mini(
            "Name: foo\n%install\n( case $a in\n*) x=$(case $b in *) echo inner ;; esac)\nstrip %{buildroot}%{_bindir}/foo ;;\nesac )\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&case_in_subst_sub, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {case_in_subst_sub:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // A bare `esac` word in a nested substitution must not
        // close the tracked inner case: the inner `esac` after it
        // still closes the inner level, so the outer-arm strip
        // stays quiet and only the trailing strip fires.
        let bare_esac_nested_subst = run_mini(
            "Name: foo\n%install\ncase $a in\n*) x=$(case $b in *) y=$(esac) ;; esac)\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&bare_esac_nested_subst, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {bare_esac_nested_subst:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // A nested case opened OUTSIDE a substitution, with a bare
        // `esac` word inside one in its arm: the bare word must not
        // close the tracked inner case, so the inner `esac` after
        // it still closes the inner level and the outer-arm strip
        // stays quiet.
        let bare_esac_outside_case = run_mini(
            "Name: foo\n%install\ncase $a in\n*) case $b in\n*) echo $(esac) ;;\nesac\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&bare_esac_outside_case, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {bare_esac_outside_case:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // A `case` with a glued redirect inside the substitution
        // (`$(case>/dev/null ...)`): the redirect is a word
        // boundary, so the case is still found and tracked.
        let case_redirect_subst = run_mini(
            "Name: foo\n%install\ncase $a in\n*) x=$(case>/dev/null $b in *) echo inner ;; esac)\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&case_redirect_subst, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {case_redirect_subst:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
    }

    #[test]
    fn manual_strip_1704() {
        // #1704: a second `case` in one statement is untracked --
        // two `case` statements in one `$(...)`, where
        // `split_statements` does not cut on `;`. The second
        // case's `esac` must close it, so the substitution kind
        // and the carried paren depth do not leak and the strip
        // after the outer `esac` still fires.
        let two_cases_in_subst = run_mini(
            "Name: foo\n%install\ncase $a in\n*) x=$(case $b in *) echo one ;; esac; case $c in *) echo two ;; esac)\nstrip %{buildroot}%{_bindir}/foo ;;\nesac\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&two_cases_in_subst, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {two_cases_in_subst:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // Same shape at top level, with no outer case: the strip
        // after the substitution fires.
        let two_cases_top_level = run_mini(
            "Name: foo\n%install\nx=$(case $a in *) echo one ;; esac; case $b in *) echo two ;; esac)\nstrip %{buildroot}%{_bindir}/foo\n",
        );
        let lines = lines_for(&two_cases_top_level, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {two_cases_top_level:?}");
        assert!(lines[0].contains("/foo"), "line: {}", lines[0]);
        // A single `case` inside a substitution at top level: the
        // strip after it fires.
        let one_case_top_level = run_mini(
            "Name: foo\n%install\nx=$(case $a in *) echo one ;; esac)\nstrip %{buildroot}%{_bindir}/foo\n",
        );
        let lines = lines_for(&one_case_top_level, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {one_case_top_level:?}");
        assert!(lines[0].contains("/foo"), "line: {}", lines[0]);
        // Two cases in one subshell at top level: the strip after
        // the subshell fires.
        let two_cases_subshell = run_mini(
            "Name: foo\n%install\n( case $a in *) echo one ;; esac; case $b in *) echo two ;; esac )\nstrip %{buildroot}%{_bindir}/foo\n",
        );
        let lines = lines_for(&two_cases_subshell, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {two_cases_subshell:?}");
        assert!(lines[0].contains("/foo"), "line: {}", lines[0]);
    }

    #[test]
    fn manual_strip_subshell_join_and_heredoc_1675() {
        // #1675: join and heredoc shapes inside subshells.
        // Join + paren: a backslash-continued strip inside a
        // subshell with no `if` still fires (the join scans as
        // one logical line); the strip after the subshell fires
        // too.
        let joined = run_mini(
            "Name: foo\n%install\n(\nstrip %{buildroot}%{_bindir}/foo \\\n  --strip-all\n)\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&joined, "manual-strip-in-install");
        assert_eq!(lines.len(), 2, "results: {joined:?}");
        // Join + subshell `if` arm: the continued arm strip stays
        // quiet, the strip after the subshell fires.
        let joined_arm = run_mini(
            "Name: foo\n%install\n( if [ -f x ]; then\nstrip %{buildroot}%{_bindir}/foo \\\n  --strip-all\nfi )\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&joined_arm, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {joined_arm:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
        // Heredoc inside parens: the body strip is content, not
        // a command; the strip after the subshell fires.
        let heredoc = run_mini(
            "Name: foo\n%install\n(\ncat <<EOF\nstrip %{buildroot}%{_bindir}/foo\nEOF\n)\nstrip %{buildroot}%{_bindir}/bar\n",
        );
        let lines = lines_for(&heredoc, "manual-strip-in-install");
        assert_eq!(lines.len(), 1, "results: {heredoc:?}");
        assert!(lines[0].contains("/bar"), "line: {}", lines[0]);
    }

    /// Negative pin for the removed `use-of-RPM_SOURCE_DIR` finding:
    /// both the variable and the macro form stay silent.
    #[test]
    fn killed_use_of_rpm_source_dir_stays_absent() {
        let results = run_mini("Name: foo\n%build\necho $RPM_SOURCE_DIR\n");
        assert!(
            !has(&results, "use-of-RPM_SOURCE_DIR"),
            "must stay silent: {results:?}"
        );
        let macro_form = run_mini("Name: foo\n%build\necho %{_sourcedir}\n");
        assert!(
            !has(&macro_form, "use-of-RPM_SOURCE_DIR"),
            "must stay silent: {macro_form:?}"
        );
    }

    /// Negative pin for the removed `hardcoded-library-path` finding:
    /// a literal library path stays silent.
    #[test]
    fn killed_hardcoded_library_path_stays_absent() {
        let results = run_mini("Name: foo\n%description\n/usr/lib\n");
        assert!(
            !has(&results, "hardcoded-library-path"),
            "must stay silent: {results:?}"
        );
        // The configure-options form is the same removed finding.
        let configure_form = run_mini("Name: foo\n%build\n./configure --libdir=/usr/lib\n");
        assert!(
            !has(&configure_form, "hardcoded-library-path"),
            "must stay silent: {configure_form:?}"
        );
    }

    #[test]
    fn obsolete_tag_fires_warning_ref423() {
        let results = run_mini("Name: foo\nSerial: 2\nCopyright: Something\n");
        let lines = lines_for(&results, "obsolete-tag");
        assert_eq!(lines.len(), 2, "results: {results:?}");
        assert!(
            lines.iter().any(|l| l.contains("W: obsolete-tag 2")),
            "lines: {lines:?}"
        );
        assert!(
            lines
                .iter()
                .any(|l| l.contains("W: obsolete-tag Something")),
            "lines: {lines:?}"
        );
    }

    #[test]
    fn translated_description_section_warns_2() {
        // Upstream rpmlint#2: real emission path (check_spec -> add_info);
        // the rendered line pins name, level and detail together.
        let text = "Name: foo\nVersion: 1\nRelease: 1\nSummary: foo\nLicense: MIT\n\n%description -l fi\nKuvaus.\n\n%description\nPlain.\n";
        let results = run_mini(text);
        let line = results
            .iter()
            .find(|(c, _)| c == "translated-description")
            .map(|(_, l)| l.clone())
            .expect("translated-description should fire");
        assert!(
            line.contains("W: translated-description fi"),
            "name, level and detail must render, got: {line}"
        );
        assert_eq!(
            results
                .iter()
                .filter(|(c, _)| c == "translated-description")
                .count(),
            1,
            "only the -l section warns: {results:?}"
        );
    }

    #[test]
    fn prereq_use_fires_warning_parenthesised_ref529() {
        let results = run_mini("Name: foo\nPreReq(pre): none\nPreReq(post): none_other\n");
        let lines = lines_for(&results, "prereq-use");
        assert_eq!(lines.len(), 2, "results: {results:?}");
        assert!(
            lines[0].contains("W: prereq-use none"),
            "line: {}",
            lines[0]
        );
        assert!(
            lines[1].contains("W: prereq-use none_other"),
            "line: {}",
            lines[1]
        );
    }

    #[test]
    fn prereq_use_fires_on_plain_tag_form() {
        // The plain `PreReq:` tag is the form the Factory tree carries
        // (253 lines in 153 specs at measurement); the parenthesised
        // qualifier is optional in the predicate.
        let results = run_mini("Name: foo\nPreReq: sed\n");
        let lines = lines_for(&results, "prereq-use");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(lines[0].contains("W: prereq-use sed"), "line: {}", lines[0]);
    }

    #[test]
    fn prereq_use_silent_on_modern_requires_qualifiers() {
        let results = run_mini("Name: foo\nRequires(pre): none\nRequires(post): none_other\n");
        assert!(!has(&results, "prereq-use"), "unexpected: {results:?}");
    }

    #[test]
    fn plain_description_section_is_quiet_2() {
        let text = "Name: foo\nVersion: 1\nRelease: 1\nSummary: foo\nLicense: MIT\n\n%description\nPlain.\n";
        let results = run_mini(text);
        assert!(
            !has(&results, "translated-description"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn buildprereq_use_fires_error_ref562() {
        let results = run_mini("Name: foo\nBuildPreReq: Something\n");
        let lines = lines_for(&results, "buildprereq-use");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("E: buildprereq-use Something"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn rpm_buildroot_usage_fires_error_ref164() {
        let results = run_mini("Name: foo\n%prep\necho $RPM_BUILD_ROOT\n");
        let lines = lines_for(&results, "rpm-buildroot-usage");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("E: rpm-buildroot-usage %prep echo $RPM_BUILD_ROOT"),
            "line: {}",
            lines[0]
        );
    }

    #[test]
    fn rpm_buildroot_usage_shell_var_escapes_stay_quiet_ref194() {
        // Mirrors test_speccheck.py:194: escaped, double-escaped and
        // commented references in %prep are not real uses; the two in
        // %build are.
        let spec = "Name: foo\n\
            %description\n\
            $RPM_BUILD_ROOT should not be touched during %build or %prep stage, as it\n\
            may break short circuit builds.\n\
            \n\
            %prep\n\
            # None of these actually refer to the build root\n\
            \\$RPM_BUILD_ROOT\n\
            \\\\\\$RPM_BUILD_ROOT\n\
            # $RPM_BUILD_ROOT\n\
            \n\
            %build\n\
            \\\\$RPM_BUILD_ROOT\n\
            echo ${RPM_BUILD_ROOT} # comment\n";
        let results = run_mini(spec);
        let lines = lines_for(&results, "rpm-buildroot-usage");
        assert_eq!(lines.len(), 2, "results: {results:?}");
        assert!(
            lines.iter().all(|l| l.contains("%build")),
            "lines: {lines:?}"
        );
    }

    #[test]
    fn rpm_buildroot_usage_install_assignment_idiom_is_quiet() {
        // In %build and %prep the buildroot is the install destination:
        // a reference that leads the value of an assignment (a `name=`
        // pair or a configure-style `--name` option, `=` or space form)
        // hands it to the build system as a path parameter.
        for spec in [
            "Name: foo\n%build\nmake DESTDIR=%{buildroot}\n",
            "Name: foo\n%build\nmake DESTDIR=$RPM_BUILD_ROOT\n",
            "Name: foo\n%build\n./configure --prefix=%{buildroot}%{_prefix}\n",
            "Name: foo\n%build\n./configure --temproot=%{buildroot}\n",
            "Name: foo\n%build\nperl Build.PL destdir=%{buildroot} installdirs=vendor\n",
            "Name: foo\n%build\nperl Build.PL --prefix $RPM_BUILD_ROOT/usr --installdirs vendor\n",
            "Name: foo\n%build\n%global _make_args DESTDIR=%{buildroot} DOC_INSTALL_DIR=%{buildroot}/%{_docdir}\n",
            "Name: foo\n%prep\n%define env export DESTDIR=%{buildroot}\n",
        ] {
            let results = run_mini(spec);
            assert!(
                !has(&results, "rpm-buildroot-usage"),
                "spec {spec:?}: {results:?}"
            );
        }
    }

    #[test]
    fn rpm_buildroot_usage_non_assignment_forms_still_fire() {
        // The assignment form in a scriptlet, and %build/%prep
        // references that lead no assignment value, keep the finding:
        // a command's path or plain argument, a define a compiler flag
        // carries, a value the reference does not lead, and a credited
        // reference sharing its line with an uncredited one.
        for spec in [
            "Name: foo\n%post\nmake DESTDIR=%{buildroot}\n",
            "Name: foo\n%build\necho %{buildroot}\n",
            "Name: foo\n%build\nmkdir -p %{buildroot}%{_datadir}\n",
            "Name: foo\n%build\n%{buildroot}%{_bindir}/fipshmac %{buildroot}%{_bindir}/fipscheck\n",
            "Name: foo\n%build\nexport CFLAGS=\"%optflags -DCMAKE_INSTALL_DATADIR=%{buildroot}/usr/lib64/pkgconfig/\"\n",
            "Name: foo\n%build\nPATH=\"$PATH:%buildroot/%{_bindir}\" make\n",
            "Name: foo\n%build\nmake DESTDIR=%{buildroot} && rm -rf %{buildroot}\n",
        ] {
            let results = run_mini(spec);
            let lines = lines_for(&results, "rpm-buildroot-usage");
            assert_eq!(lines.len(), 1, "spec {spec:?}: {results:?}");
        }
    }

    #[test]
    fn rpm_buildroot_usage_install_section_is_quiet() {
        // %install sits outside the finding's sections and stays quiet
        // in every form.
        let results = run_mini("Name: foo\n%install\ninstall -m 644 x %{buildroot}%{_datadir}/\n");
        assert!(
            !has(&results, "rpm-buildroot-usage"),
            "results: {results:?}"
        );
    }

    #[test]
    fn description_lang_glued_to_dash_l_is_quiet_2() {
        // `%description -lfi` is not the `-l <lang>` flag form.
        let text = "Name: foo\nVersion: 1\nRelease: 1\nSummary: foo\nLicense: MIT\n\n%description -lfi\nKuvaus.\n";
        let results = run_mini(text);
        assert!(
            !has(&results, "translated-description"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn translated_description_has_explain_text() {
        // Port-only finding (upstream rpmlint#2): --explain must describe it,
        // not print "Unknown message".
        let text = "Name: foo\nVersion: 1\nRelease: 1\nSummary: foo\nLicense: MIT\n\n%description -l fi\nKuvaus.\n\n%description\nPlain.\n";
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.spec");
        std::fs::write(&path, text).unwrap();
        let pkg = SpecPkg::open(&path).unwrap();
        let config = config_mini();
        let mut check = SpecCheck::new(&config);
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_spec(&pkg, &config, &mut out);
        assert!(
            out.results()
                .iter()
                .any(|(c, _)| c == "translated-description"),
            "finding must fire"
        );
        let desc = out.get_description("translated-description", &config);
        assert!(
            desc.contains("translated description"),
            "explain text missing, got: {desc:?}"
        );
    }

    /// Deliberately removed findings stay silent. The reference still emits
    /// each of these, but no shipped distro config treats them as wanted
    /// signal -- openSUSE's config filters them all, and Fedora's config
    /// carries them only as commented-out filter lines, never enabled --
    /// so the port drops them. Every fixture below fired in the reference
    /// (and in the port before removal); absence is pinned here so a
    /// reintroduction cannot slip back silently.
    #[test]
    fn removed_ifarch_applied_patch_stays_quiet() {
        let results = run_mini(
            "Name: foo\nPatch1: Patch1.patch\n%prep\n%build\n%install\n%ifarch\n%patch1 -P 1\n%endif\n",
        );
        assert!(
            !has(&results, "%ifarch-applied-patch"),
            "results: {results:?}"
        );
        // The patch tracking itself is untouched: a conditionally applied
        // patch is still not "not applied".
        assert!(!has(&results, "patch-not-applied"), "results: {results:?}");
    }

    #[test]
    fn removed_no_buildroot_tag_stays_quiet() {
        let results = run_mini("Name: foo\n");
        assert!(!has(&results, "no-buildroot-tag"), "results: {results:?}");
    }

    #[test]
    fn removed_hardcoded_path_in_buildroot_tag_stays_quiet() {
        let results = run_mini("Name: foo\nBuildRoot: /tmp/buildroot\n");
        assert!(
            !has(&results, "hardcoded-path-in-buildroot-tag"),
            "results: {results:?}"
        );
    }

    #[test]
    fn removed_unversioned_explicit_provides_stays_quiet() {
        let results = run_mini("Name: foo\nProvides: Something\n");
        assert!(
            !has(&results, "unversioned-explicit-provides"),
            "results: {results:?}"
        );
    }

    #[test]
    fn removed_unversioned_explicit_obsoletes_stays_quiet() {
        let results = run_mini("Name: foo\nObsoletes: Something\n");
        assert!(
            !has(&results, "unversioned-explicit-obsoletes"),
            "results: {results:?}"
        );
    }

    #[test]
    fn removed_setup_not_quiet_stays_quiet() {
        let results = run_mini("Name: foo\n%prep\n%setup\n");
        assert!(!has(&results, "setup-not-quiet"), "results: {results:?}");
        // The neighboring setup-not-in-prep check is untouched: %setup
        // inside %prep stays quiet there too.
        assert!(!has(&results, "setup-not-in-prep"), "results: {results:?}");
    }

    #[test]
    fn removed_conditional_source_or_patch_stays_quiet() {
        // Neither fixture warns conditional-source-or-patch.
        let results = run_mini("Name: foo\n%if 0%{?suse_version}\nSource0: a.tar.gz\n%endif\n");
        assert!(
            !has(&results, "conditional-source-or-patch"),
            "results: {results:?}"
        );
        let results = run_mini("Name: foo\n%ifarch x86_64\nPatch1: b.patch\n%endif\n");
        assert!(
            !has(&results, "conditional-source-or-patch"),
            "results: {results:?}"
        );
    }

    #[test]
    fn reset_clears_applied_patches_between_specs() {
        // Worker resets between specs; A's applied patch must not silence
        // B's patch-not-applied. Without the reset B stays quiet via A's
        // applied patch 0.
        let config = config_mini();
        let dir = tempfile::tempdir().unwrap();
        let a_path = dir.path().join("a.spec");
        std::fs::write(
            &a_path,
            "Name: foo\nPatch0: foo.patch\n%prep\n%patch -P 0\n%build\n",
        )
        .unwrap();
        let b_path = dir.path().join("b.spec");
        std::fs::write(&b_path, "Name: foo\nPatch0: foo.patch\n%prep\n%build\n").unwrap();
        let a = SpecPkg::open(&a_path).unwrap();
        let b = SpecPkg::open(&b_path).unwrap();
        let mut check = SpecCheck::new(&config);
        let mut out_a = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_spec(&a, &config, &mut out_a);
        check.reset();
        let mut out_b = Filter::new(&config, Color::for_tty(false)).unwrap();
        check.check_spec(&b, &config, &mut out_b);
        let results = out_b.results().to_vec();
        let lines = lines_for(&results, "patch-not-applied");
        assert_eq!(lines.len(), 1, "results: {results:?}");
        assert!(
            lines[0].contains("W: patch-not-applied Patch0:"),
            "line: {}",
            lines[0]
        );
    }
    // ---- #1019: a %check that cannot fail ----

    #[test]
    fn exit_status_masked_or_fallbacks_fire() {
        // PDAL r17-r18 / shapelib r6 / redis r18 shapes.
        for body in [
            "make check || :",
            "make check ||:",
            "make check || true",
            "%{__make} check || :",
            "ninja test || :",
            "pytest || :",
            "%meson_test || :",
            "cargo test || :",
            "go test ./... || :",
            "prove -r t || :",
            "ctest || :",
        ] {
            let text = format!("Name: foo\n%check\n{body}\n");
            let results = run_mini(&text);
            assert!(
                has(&results, "check-exit-status-masked"),
                "no fire for {body:?}: {results:?}"
            );
        }
    }

    #[test]
    fn exit_status_failing_or_deferring_fallbacks_stay_quiet() {
        for body in [
            "make check || { cat test/test-suite.log; exit 1; }",
            "make check || exit 1",
            "make check || exit",
            "make check || false",
            "make check || make check -j1",
            "ulimit -c unlimited || :",
        ] {
            let text = format!("Name: foo\n%check\n{body}\n");
            let results = run_mini(&text);
            assert!(
                !has(&results, "check-exit-status-masked"),
                "unexpected fire for {body:?}: {results:?}"
            );
        }
        // python-PyMySQL: the fallback records the status in a
        // variable the section exits with afterwards.
        let results = run_mini("Name: foo\n%check\nmake check || exit_code=1\nexit $exit_code\n");
        assert!(
            !has(&results, "check-exit-status-masked"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn exit_status_masked_and_arm() {
        // libsmi: the fallback prints the log and exits 0.
        let results =
            run_mini("Name: foo\n%check\nmake check || cat test/test-suite.log && exit 0\n");
        assert!(
            has(&results, "check-exit-status-masked"),
            "missing: {results:?}"
        );
        // `cmd && exit 0` as the section's last command still fails
        // the build when cmd fails.
        let results = run_mini("Name: foo\n%check\nmake check && exit 0\n");
        assert!(
            !has(&results, "check-exit-status-masked"),
            "unexpected: {results:?}"
        );
        // ... but not when more commands follow.
        let results = run_mini("Name: foo\n%check\nmake check && exit 0\necho done\n");
        assert!(
            has(&results, "check-exit-status-masked"),
            "missing: {results:?}"
        );
        // A %ctest line is never the last command (the macro appends
        // `; cd ..`), so the reproducer shape fires as the last line.
        let results = run_mini("Name: foo\n%check\n%ctest && exit 0\n");
        assert!(
            has(&results, "check-exit-status-masked"),
            "missing: {results:?}"
        );
    }

    #[test]
    fn exit_status_masked_informational_rerun_stays_quiet() {
        // The same runner also runs unmasked (apache-arrow shape).
        let results = run_mini("Name: foo\n%check\npytest || :\npytest\n");
        assert!(
            !has(&results, "check-exit-status-masked"),
            "unexpected: {results:?}"
        );
        // gdal: a masked pytest beside a gating %ctest still fires.
        let results = run_mini("Name: foo\n%check\n%ctest\npytest || :\n");
        assert!(
            has(&results, "check-exit-status-masked"),
            "missing: {results:?}"
        );
    }

    #[test]
    fn pipeline_status_masked_shapes() {
        // tcl r74.
        let results = run_mini(
            "Name: foo\n%check\nmake test 2>&1 | tee testresults\ngrep FAILED testresults && exit 1\n",
        );
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        // `set +o pipefail` disables again: a later pipeline fires.
        let results =
            run_mini("Name: foo\n%check\nset -o pipefail\nset +o pipefail\nmake test | tee log\n");
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        // Re-enabling after a disable protects again.
        let results = run_mini(
            "Name: foo\n%check\nset -o pipefail\nset +o pipefail\nset -o pipefail\nmake test | tee log\n",
        );
        assert!(
            !has(&results, "check-pipeline-status-masked"),
            "unexpected: {results:?}"
        );
        // pipefail before the pipe.
        let results = run_mini("Name: foo\n%check\nset -o pipefail\nmake test | tee log\n");
        assert!(
            !has(&results, "check-pipeline-status-masked"),
            "unexpected: {results:?}"
        );
        // Bundled enable protects: `set -euo pipefail` and the
        // attached `-opipefail` form count as `-o pipefail`.
        let results = run_mini("Name: foo\n%check\nset -euo pipefail\nmake test | tee log\n");
        assert!(
            !has(&results, "check-pipeline-status-masked"),
            "unexpected: {results:?}"
        );
        let results = run_mini("Name: foo\n%check\nset -opipefail\nmake test | tee log\n");
        assert!(
            !has(&results, "check-pipeline-status-masked"),
            "unexpected: {results:?}"
        );
        // Bundled disable unprotects symmetrically.
        let results = run_mini(
            "Name: foo\n%check\nset -o pipefail\nset +euo pipefail\nmake test | tee log\n",
        );
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        let results =
            run_mini("Name: foo\n%check\nset -o pipefail\nset +opipefail\nmake test | tee log\n");
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        // PIPESTATUS read after the pipe.
        let results = run_mini("Name: foo\n%check\nmake test | tee log\nexit ${PIPESTATUS[0]}\n");
        assert!(
            !has(&results, "check-pipeline-status-masked"),
            "unexpected: {results:?}"
        );
        // A digit or second sign in the bundle is not an option
        // bundle: `set -123o pipefail` and `set ++o pipefail` do
        // not enable protection, so a later pipeline fires.
        let results = run_mini("Name: foo\n%check\nset -123o pipefail\nmake test | tee log\n");
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        let results = run_mini("Name: foo\n%check\nset ++o pipefail\nmake test | tee log\n");
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        // Words after `--` are operands, not options: none of
        // these enable protection.
        let results = run_mini("Name: foo\n%check\nset -- -o pipefail\nmake test | tee log\n");
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        let results = run_mini("Name: foo\n%check\nset -e -- -o pipefail\nmake test | tee log\n");
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        let results = run_mini("Name: foo\n%check\nset -- -opipefail\nmake test | tee log\n");
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        // A pipe into a checker is not a pass-through (piglit).
        let results = run_mini("Name: foo\n%check\nmake test | grep -q FAILED\n");
        assert!(
            !has(&results, "check-pipeline-status-masked"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn soundness_heredoc_delimiters_dashed_and_backslash_quoted() {
        // A dashed delimiter must close the heredoc: the pipeline
        // after its terminator is a real command and fires.
        let results = run_mini(
            "Name: foo\n%check\ncat <<END-OF-TEST\nmake test | tee log\nEND-OF-TEST\nmake test | tee log\n",
        );
        assert!(
            has(&results, "check-pipeline-status-masked"),
            "missing: {results:?}"
        );
        // A backslash-quoted delimiter must blank its body: only
        // the pipeline after the terminator fires, not the one
        // inside the heredoc.
        let results = run_mini(
            "Name: foo\n%check\ncat <<\\EOF\nmake test | tee log\nEOF\nmake test | tee log\n",
        );
        assert_eq!(
            lines_for(&results, "check-pipeline-status-masked").len(),
            1,
            "results: {results:?}"
        );
    }

    #[test]
    fn negated_command_not_last_shapes() {
        // Mid-section in %prep (%build and %check behave the same).
        let results = run_mini("Name: foo\n%prep\n! grep -q foo bar\necho ok\n");
        assert!(
            has(&results, "negated-command-not-last"),
            "missing: {results:?}"
        );
        // Dead because of a following operator.
        let results = run_mini("Name: foo\n%prep\n! grep -q foo bar || exit 1\necho ok\n");
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        // The next command reads the status.
        let results = run_mini("Name: foo\n%prep\n! grep -q foo bar\nrc=$?\necho $rc\n");
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        // Last in a function body.
        let results = run_mini(
            "Name: foo\n%build\ncheck_it() {\n  make thing\n  ! grep -q a b\n}\ncheck_it\n",
        );
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        // mupdf: the `!` is a find argument on a continued line.
        let results =
            run_mini("Name: foo\n%build\nfind . \\\n  ! -name '*.o' \\\n  -delete\necho done\n");
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        // Last command of %build: the negation is the section status.
        let results = run_mini("Name: foo\n%build\nmake\n! grep -q a b\n");
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        // Last line of %install still fires: %__spec_install_post
        // runs after the body.
        let results =
            run_mini("Name: foo\n%install\nmake install\n! test -f %{buildroot}/usr/bin/x\n");
        assert!(
            has(&results, "negated-command-not-last"),
            "missing: {results:?}"
        );
        // ... unless the spec disables the install post step.
        let results = run_mini(
            "Name: foo\n%define __spec_install_post %{nil}\n%install\nmake install\n! test -f x\n",
        );
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        // `%global` disables it too; lookalike directives do
        // not.
        let results = run_mini(
            "Name: foo\n%global __spec_install_post %{nil}\n%install\nmake install\n! test -f x\n",
        );
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        for directive in ["%definefoo", "%globalfoo"] {
            let results = run_mini(&format!(
                "Name: foo\n{directive} __spec_install_post %{{nil}}\n%install\nmake install\n! test -f x\n"
            ));
            assert!(
                has(&results, "negated-command-not-last"),
                "{directive}: {results:?}"
            );
        }
        // Before an %endif that more commands follow.
        let results = run_mini("Name: foo\n%prep\n%if 1\n! grep -q a b\n%endif\necho ok\n");
        assert!(
            has(&results, "negated-command-not-last"),
            "missing: {results:?}"
        );
        // A sibling %else arm does not count as a later command.
        let results =
            run_mini("Name: foo\n%prep\n%if 1\n! grep -q a b\n%else\necho other\n%endif\n");
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn with_macro_expands_empty_shapes() {
        // zig0.15/zig0.16: the guard around %check.
        let results = run_mini(
            "Name: foo\n%bcond_without test\n%if 0%{?with test}\n%check\nmake check\n%endif\n",
        );
        assert!(
            has(&results, "with-macro-expands-empty"),
            "missing: {results:?}"
        );
        for line in [
            "%{!?without foo}",
            "%{?without:foo}",
            "%{?with foo}",
            "%%%{?with foo}",
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(
                has(&results, "with-macro-expands-empty"),
                "no fire for {line:?}: {results:?}"
            );
        }
        for line in [
            "%{with foo}",
            "0%{?with_foo}",
            "%%{?with foo}",
            "%%%%{?with foo}",
            "%{?with_foo}",
        ] {
            let results = run_mini(&format!("Name: foo\n{line}\n"));
            assert!(
                !has(&results, "with-macro-expands-empty"),
                "unexpected fire for {line:?}: {results:?}"
            );
        }
    }

    #[test]
    fn ctest_with_testing_disabled_shapes() {
        // rkward.
        let results = run_mini("Name: foo\n%build\n%cmake_kf6\n%cmake_build\n%check\n%ctest\n");
        assert!(
            has(&results, "ctest-with-testing-disabled"),
            "missing: {results:?}"
        );
        // kaidan turns testing on.
        let results =
            run_mini("Name: foo\n%build\n%cmake_kf6 -DBUILD_TESTING:BOOL=ON\n%check\n%ctest\n");
        assert!(
            !has(&results, "ctest-with-testing-disabled"),
            "unexpected: {results:?}"
        );
        // No KDE cmake macro, no finding.
        let results = run_mini("Name: foo\n%build\n%cmake\n%check\nctest\n");
        assert!(
            !has(&results, "ctest-with-testing-disabled"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn failing_group_fallbacks_stay_quiet() {
        // `(cat log; false)`: the subshell's last command fails, so
        // the chain gates (acl, nss-mdns).
        let results = run_mini("Name: foo\n%check\nmake check || (cat test-suite.log; false)\n");
        assert!(
            !has(&results, "check-exit-status-masked"),
            "unexpected: {results:?}"
        );
        // A subshell ending in `exit 1` gates; one ending in
        // `exit 0` masks (gsl's two arms).
        let results = run_mini(
            "Name: foo\n%check\nmake check || (find . -name x.log -exec cat {} \\; ; exit 1)\n",
        );
        assert!(
            !has(&results, "check-exit-status-masked"),
            "unexpected: {results:?}"
        );
        let results = run_mini(
            "Name: foo\n%check\nmake check || (find . -name x.log -exec cat {} \\; ; exit 0)\n",
        );
        assert!(
            has(&results, "check-exit-status-masked"),
            "missing: {results:?}"
        );
        // A brace group spanning lines, with an `exit 1` inside
        // (gnutls, postgresql), gates.
        let results =
            run_mini("Name: foo\n%check\nmake check || {\n    cat test-suite.log\n    exit 1\n}\n");
        assert!(
            !has(&results, "check-exit-status-masked"),
            "unexpected: {results:?}"
        );
        // The same group with only a log dump masks.
        let results = run_mini("Name: foo\n%check\nmake check || {\n    cat test-suite.log\n}\n");
        assert!(
            has(&results, "check-exit-status-masked"),
            "missing: {results:?}"
        );
        // `export VAR=...` defers to the re-run consuming it (meep).
        let results = run_mini(
            "Name: foo\n%check\nmake check TESTS=x || export xfail=x\n%make_build check XFAIL_TESTS=${xfail}\n",
        );
        assert!(
            !has(&results, "check-exit-status-masked"),
            "unexpected: {results:?}"
        );
        // A retry chain whose final fallback fails gates (zeromq).
        let results = run_mini(
            "Name: foo\n%check\nmake check || make check || make check || (cat ./test-suite.log && false)\n",
        );
        assert!(
            !has(&results, "check-exit-status-masked"),
            "unexpected: {results:?}"
        );
    }

    #[test]
    fn negated_text_lookalikes_stay_quiet() {
        // A conditional directive inside a backslash-continued
        // `find` command: the `!` tokens are find primaries
        // (kernel-source).
        let results = run_mini(
            "Name: foo\n%install\nfind %{buildroot} \\\n    -type f \\\n%if 1\n    ! -path '*/symtypes*' \\\n%endif\n    -printf '%%p\\n'\necho done\n",
        );
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        // Here-document content is not a command (frr).
        let results = run_mini(
            "Name: foo\n%build\ncat > vtysh.conf << __EOF__\n! vtysh is using PAM authentication.\n__EOF__\necho done\n",
        );
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        // A multi-line quoted awk program: the `!` is awk
        // negation (inn).
        let results = run_mini(
            "Name: foo\n%install\nfind %{buildroot} | awk '\n! /^\\/etc/ { next }\n{ print }\n' > list\necho done\n",
        );
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
        // A `||` chain continued over plain newlines: the negated
        // segment is followed by `||`, which condition (a)
        // excludes (rpmlint-mini).
        let results = run_mini("Name: foo\n%install\ncp a b ||\n ! <\"b\" ||\n false\necho done\n");
        assert!(
            !has(&results, "negated-command-not-last"),
            "unexpected: {results:?}"
        );
    }
}
