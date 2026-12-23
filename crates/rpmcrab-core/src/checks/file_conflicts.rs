//! `FileConflictsCheck` — co-installable subpackages of one build must
//! not ship the same path with different content or metadata.
//!
//! Two packages that can be installed together and both own a path
//! with a different digest, mode, owner, size, or symlink target make the
//! transaction fail (or silently pick one copy): a real install
//! defect nothing in the build notices. The verdict reconciles the
//! file lists of one build, so it is run-scoped like
//! `CMakeConfigCheck`: a build is judged only when the run also holds
//! its source package (header name-version-release plus
//! `.src.rpm`/`.nosrc.rpm` equals the binaries' `SOURCERPM`).
//!
//! Precision exemptions, without which the check has no merit:
//! identical entries (same type, mode, owner, digest, size, link
//! target) co-own cleanly; `%ghost` entries ship no payload;
//! directories are shared by design; a pair the packager declared
//! non-co-installable (`Conflicts:` naming the other package or one
//! of its provides, or `Obsoletes:` naming the other package) is
//! intentional (a rich `Conflicts:`/`Obsoletes:` expression exempts
//! only when the pair together satisfies it and the other package is
//! needed for that — `(B and C)` does not exempt B without C, unless
//! the declaring package itself provides C; `with`/`without` match
//! per provider, so `(X with Y)` split across the pair exempts
//! nothing while `(B without C)` matches B itself); alternatives-managed paths
//! (`/etc/alternatives`, libalternatives config, links into
//! `/etc/alternatives`) are owned by the alternatives system, not by
//! either package; and same-name packages (multilib, multibuild
//! flavours) are never judged against each other — one run cannot
//! tell a flavour set from a co-installable set; cross-arch pairs
//! that never co-install are not judged; and synthetic baselibs
//! pairs (foo-32bit vs the native 32-bit foo, foo-64bit vs the
//! native 64-bit foo) conflict by construction.

use std::collections::{HashMap, HashSet};

use crate::check::{Check, make_finding};
use crate::checks::shared::{binary_source_key, is_ghost_file, source_package_keys};
use crate::config::Config;
use crate::filter::Filter;
use crate::level::Level;
use crate::pkg::Pkg;
use crate::pkg::dep::{DepExpr, parse_dep_expr};
use crate::pkg::pkgfile::{PkgFile, is_dir};

pub struct FileConflictsCheck {
    sources: HashSet<String>,
    order: Vec<String>,
    builds: HashMap<String, Vec<ConflictPackage>>,
}

struct ConflictPackage {
    name: String,
    arch: String,
    /// Names this package answers to: its own name plus the
    /// `Provides:` names it carries unconditionally.
    identities: HashSet<String>,
    /// `Conflicts:` expressions, resolved through provides.
    conflict_exprs: Vec<DepExpr>,
    /// `Obsoletes:` expressions, matched on the package name only.
    obsolete_exprs: Vec<DepExpr>,
    files: Vec<ConflictFile>,
}

#[derive(Clone, PartialEq, Eq)]
struct ConflictFile {
    path: String,
    mode: u32,
    user: String,
    group: String,
    linkto: String,
    md5: Option<String>,
    size: Option<u64>,
}

struct FileConflictsState {
    sources: HashSet<String>,
    order: Vec<String>,
    builds: HashMap<String, Vec<ConflictPackage>>,
}

impl FileConflictsCheck {
    pub fn new(_config: &Config) -> Self {
        Self {
            sources: HashSet::new(),
            order: Vec::new(),
            builds: HashMap::new(),
        }
    }
}

/// Whether the alternatives system, not the package, owns this entry.
fn alternatives_owned(file: &ConflictFile) -> bool {
    file.path.starts_with("/etc/alternatives/")
        || file.path.starts_with("/usr/share/libalternatives/")
        || file.linkto.starts_with("/etc/alternatives/")
        || file.linkto == "/etc/alternatives"
}

/// Whether two entries for one path actually clash. Identical
/// entries co-own; directories are shared; alternatives paths are
/// managed. Everything else differing in type/mode, owner, digest,
/// size, or link target is a clash.
fn entries_clash(a: &ConflictFile, b: &ConflictFile) -> bool {
    if is_dir(a.mode) && is_dir(b.mode) {
        return false;
    }
    if alternatives_owned(a) && alternatives_owned(b) {
        return false;
    }
    a != b
}

/// The leaf spelling a `Simple` arm carried (`perl(Foo)`,
/// `otherproviders(X)`, `virtual(x86-64)`).
fn leaf_spelling(name: &str, qualifier: &Option<String>) -> String {
    match qualifier {
        Some(q) => format!("{name}({q})"),
        None => name.to_string(),
    }
}

/// Whether `expr` is triggered by `providers` in every larger
/// install set holding them: the pair then can never co-install.
/// Each provider is a leaf matcher for one package. `and` needs
/// every arm matched, `or` one, `if` condition and consequence.
/// `with` and `without` match per provider, never pooled across
/// the pair: `(X with Y)` needs one package providing both arms,
/// so X on the declaring package and Y on the other exempts
/// nothing; `(B without C)` is set subtraction on one package,
/// so a package providing B but not C matches even beside a
/// third package carrying C. `unless` never excludes a pair: a
/// third package carrying the condition lifts it, so the pair
/// can co-install beside it. Flattening `(B and C)` to its
/// leaves would suppress a real clash between A and B-without-C.
fn expr_forced_by(expr: &DepExpr, providers: &[&dyn Fn(&str) -> bool]) -> bool {
    match expr {
        DepExpr::Simple {
            name, qualifier, ..
        } => {
            let leaf = leaf_spelling(name, qualifier);
            providers.iter().any(|provider| provider(&leaf))
        }
        DepExpr::And(children) => children.iter().all(|c| expr_forced_by(c, providers)),
        DepExpr::Or(children) => children.iter().any(|c| expr_forced_by(c, providers)),
        DepExpr::With { lhs, rhs } => providers
            .iter()
            .any(|provider| expr_forced_by(lhs, &[*provider]) && expr_forced_by(rhs, &[*provider])),
        DepExpr::Without { lhs, rhs } => providers
            .iter()
            .any(|provider| expr_forced_by(lhs, &[*provider]) && !expr_matched_by(rhs, *provider)),
        DepExpr::If { cond, then } => {
            expr_forced_by(cond, providers) && expr_forced_by(then, providers)
        }
        DepExpr::Unless { .. } => false,
    }
}

/// Whether one package can satisfy `expr` as a single provider,
/// the right arm test of a `without` subtraction: the package's
/// own provides decide, so a third package cannot change the
/// answer. `if`/`unless` read as implications here, which only
/// ever widens the match and so never invents an exemption.
fn expr_matched_by(expr: &DepExpr, provider: &dyn Fn(&str) -> bool) -> bool {
    match expr {
        DepExpr::Simple {
            name, qualifier, ..
        } => provider(&leaf_spelling(name, qualifier)),
        DepExpr::And(children) => children.iter().all(|c| expr_matched_by(c, provider)),
        DepExpr::Or(children) => children.iter().any(|c| expr_matched_by(c, provider)),
        DepExpr::With { lhs, rhs } => {
            expr_matched_by(lhs, provider) && expr_matched_by(rhs, provider)
        }
        DepExpr::Without { lhs, rhs } => {
            expr_matched_by(lhs, provider) && !expr_matched_by(rhs, provider)
        }
        DepExpr::If { cond, then } => {
            !expr_matched_by(cond, provider) || expr_matched_by(then, provider)
        }
        DepExpr::Unless { cond, then } => {
            expr_matched_by(cond, provider) || expr_matched_by(then, provider)
        }
    }
}

/// Credit the `Provides:` names a package carries unconditionally:
/// a plain name, or every arm of an `and`/`with` combination. A
/// conditional or alternative provides (`or`/`if`/`unless`/
/// `without`) credits nothing — flattening it would invent an
/// identity that can suppress a real clash.
fn credit_provides(expr: &DepExpr, identities: &mut HashSet<String>) {
    match expr {
        DepExpr::Simple {
            name, qualifier, ..
        } => {
            identities.insert(strip_arch_qualifier(&leaf_spelling(name, qualifier)));
        }
        DepExpr::And(children) => children.iter().for_each(|c| credit_provides(c, identities)),
        DepExpr::With { lhs, rhs } => {
            credit_provides(lhs, identities);
            credit_provides(rhs, identities);
        }
        DepExpr::Or(_) | DepExpr::If { .. } | DepExpr::Unless { .. } | DepExpr::Without { .. } => {}
    }
}

/// Whether one side's declared expressions exclude the pair. The
/// arms may be split across the pair — A `Conflicts: (B and C)`
/// with A itself providing C triggers in every install set holding
/// A+B — so leaves match either package, but the other package
/// must be needed: an expression the declaring side satisfies
/// alone (`(B or C)` with A providing C) exempts nothing.
/// `with`/`without` arms still match against one package at a
/// time. Conflicts resolve through provides (arch qualifiers are
/// decoration); `otherproviders(X)` matches only a provider other
/// than the declaring package. Obsoletes match package names
/// only, mirroring findfileconflicts.
fn declared_excludes(side: &ConflictPackage, other: &ConflictPackage) -> bool {
    fn otherproviders(leaf: &str) -> Option<&str> {
        leaf.strip_prefix("otherproviders(")
            .and_then(|r| r.strip_suffix(')'))
    }
    let side_leaf = |leaf: &str| match otherproviders(leaf) {
        Some(_) => false,
        None => side.identities.contains(&strip_arch_qualifier(leaf)),
    };
    let other_leaf = |leaf: &str| match otherproviders(leaf) {
        Some(inner) => other.identities.contains(&strip_arch_qualifier(inner)),
        None => other.identities.contains(&strip_arch_qualifier(leaf)),
    };
    let side_name = |leaf: &str| leaf == side.name;
    let other_name = |leaf: &str| leaf == other.name;
    side.conflict_exprs.iter().any(|expr| {
        expr_forced_by(expr, &[&side_leaf, &other_leaf]) && !expr_forced_by(expr, &[&side_leaf])
    }) || side.obsolete_exprs.iter().any(|expr| {
        expr_forced_by(expr, &[&side_name, &other_name]) && !expr_forced_by(expr, &[&side_name])
    })
}

/// Whether the packager declared this pair non-co-installable.
fn declared_excluded(a: &ConflictPackage, b: &ConflictPackage) -> bool {
    declared_excludes(a, b)
        || declared_excludes(b, a)
        // Synthetic baselibs pairs: a baselibs package carries the
        // host arch and the other bitness's payload, so it conflicts
        // the native package of the payload arch by construction
        // (findfileconflicts encodes the foo-32bit/i586 arm).
        || synthetic_baselibs(a, b)
        || synthetic_baselibs(b, a)
}

/// `virtual(x86-64)` and `virtual` name the same capability for
/// pair exclusion; only arch qualifiers are decoration. Namespace
/// provides (`perl(Foo)`, `pkgconfig(x)`) keep their qualifier.
fn strip_arch_qualifier(name: &str) -> String {
    match name.rsplit_once('(') {
        Some((base, qual))
            if !base.is_empty()
                && qual.ends_with(')')
                && super::tags::is_isa_qualifier(&qual[..qual.len() - 1]) =>
        {
            base.to_string()
        }
        _ => name.to_string(),
    }
}

fn synthetic_baselibs(a: &ConflictPackage, b: &ConflictPackage) -> bool {
    let host = super::shared::base_arch(&a.arch);
    let native = super::shared::base_arch(&b.arch);
    // The baselibs package carries the host arch; the native package
    // it conflicts carries the payload arch.
    (a.name.strip_suffix("-32bit") == Some(b.name.as_str())
        && matches!(host, "x86_64" | "s390x" | "ppc64" | "aarch64")
        && matches!(
            native,
            "i586" | "i686" | "s390" | "ppc" | "armv7hl" | "armv6hl"
        ))
        || (a.name.strip_suffix("-64bit") == Some(b.name.as_str())
            && matches!(
                host,
                "i586" | "i686" | "s390" | "ppc" | "armv7hl" | "armv6hl"
            )
            && matches!(native, "x86_64" | "s390x" | "ppc64" | "aarch64"))
}

/// Whether two packages can co-install at all: same arch, either
/// noarch, or a known multilib pairing. Cross-arch pairs of one
/// build never meet on a system, so they are not judged.
fn arch_compatible(a: &str, b: &str) -> bool {
    let (a, b) = (super::shared::base_arch(a), super::shared::base_arch(b));
    a == b
        || a == "noarch"
        || b == "noarch"
        || matches!(
            (a, b),
            ("x86_64", "i586" | "i686")
                | ("i586" | "i686", "x86_64")
                | ("s390x", "s390")
                | ("s390", "s390x")
                | ("ppc64", "ppc")
                | ("ppc", "ppc64")
                | ("aarch64", "armv7hl" | "armv6hl")
                | ("armv7hl" | "armv6hl", "aarch64")
                | ("i586", "i686")
                | ("i686", "i586")
        )
}

/// One clash: path, the two package names, and what differs.
struct Clash {
    path: String,
    first: String,
    first_arch: String,
    second: String,
    detail: String,
}

fn diff_detail(a: &ConflictFile, b: &ConflictFile) -> String {
    let mut parts = Vec::new();
    if a.mode != b.mode {
        parts.push(format!("mode {:o} vs {:o}", a.mode, b.mode));
    }
    if a.user != b.user || a.group != b.group {
        parts.push(format!(
            "owner {}:{} vs {}:{}",
            a.user, a.group, b.user, b.group
        ));
    }
    if a.md5 != b.md5 {
        parts.push("digest differs".to_string());
    }
    if a.linkto != b.linkto {
        parts.push(format!("link target {} vs {}", a.linkto, b.linkto));
    }
    if a.size != b.size && a.md5 == b.md5 {
        parts.push("size differs".to_string());
    }
    parts.join(", ")
}

/// Every clash in one build, in deterministic path/package order.
fn build_clashes(packages: &[ConflictPackage]) -> Vec<Clash> {
    let mut by_path: Vec<(&str, Vec<(usize, &ConflictFile)>)> = Vec::new();
    let mut index: HashMap<&str, usize> = HashMap::new();
    for (pi, pkg) in packages.iter().enumerate() {
        for file in &pkg.files {
            match index.get(file.path.as_str()) {
                Some(&i) => by_path[i].1.push((pi, file)),
                None => {
                    index.insert(file.path.as_str(), by_path.len());
                    by_path.push((file.path.as_str(), vec![(pi, file)]));
                }
            }
        }
    }
    let mut clashes = Vec::new();
    for (path, entries) in by_path {
        if entries.len() < 2 {
            continue;
        }
        'pairs: for i in 0..entries.len() {
            for j in (i + 1)..entries.len() {
                let (pa, fa) = entries[i];
                let (pb, fb) = entries[j];
                let (a, b) = (&packages[pa], &packages[pb]);
                if a.name == b.name || !arch_compatible(&a.arch, &b.arch) || declared_excluded(a, b)
                {
                    continue;
                }
                if entries_clash(fa, fb) {
                    clashes.push(Clash {
                        path: path.to_string(),
                        first: a.name.clone(),
                        first_arch: a.arch.clone(),
                        second: b.name.clone(),
                        detail: diff_detail(fa, fb),
                    });
                    break 'pairs;
                }
            }
        }
    }
    clashes
}

impl Check for FileConflictsCheck {
    fn name(&self) -> &'static str {
        "FileConflictsCheck"
    }

    fn max_severity(&self) -> Level {
        Level::Warning
    }

    fn reset(&mut self) {
        self.sources.clear();
        self.order.clear();
        self.builds.clear();
    }

    fn export_state(&mut self) -> Option<Box<dyn std::any::Any + Send>> {
        Some(Box::new(FileConflictsState {
            sources: std::mem::take(&mut self.sources),
            order: std::mem::take(&mut self.order),
            builds: std::mem::take(&mut self.builds),
        }))
    }

    fn import_state(&mut self, state: Box<dyn std::any::Any + Send>) {
        if let Ok(mut state) = state.downcast::<FileConflictsState>() {
            self.sources.extend(state.sources.drain());
            for key in std::mem::take(&mut state.order) {
                let Some(packages) = state.builds.remove(&key) else {
                    continue;
                };
                match self.builds.get_mut(&key) {
                    Some(mine) => mine.extend(packages),
                    None => {
                        self.order.push(key.clone());
                        self.builds.insert(key, packages);
                    }
                }
            }
        }
    }

    fn check_source(&mut self, pkg: &Pkg, _config: &Config, _out: &mut Filter) {
        for key in source_package_keys(pkg) {
            self.sources.insert(key);
        }
    }

    fn check_binary(&mut self, pkg: &Pkg, _config: &Config, _out: &mut Filter) {
        if pkg.is_source {
            return;
        }
        let mut identities: HashSet<String> = HashSet::new();
        for dep in &pkg.provides {
            credit_provides(&parse_dep_expr(&dep.name), &mut identities);
        }
        identities.insert(pkg.name.clone());
        // Keep the expression trees: flattening rich Conflicts to
        // leaves would exempt pairs the expression does not.
        let conflict_exprs: Vec<DepExpr> = pkg
            .conflicts
            .iter()
            .map(|d| parse_dep_expr(&d.name))
            .collect();
        let obsolete_exprs: Vec<DepExpr> = pkg
            .obsoletes
            .iter()
            .map(|d| parse_dep_expr(&d.name))
            .collect();
        let files = pkg
            .files
            .iter()
            .filter(|f| !is_ghost_file(pkg, f))
            .map(|f: &PkgFile| ConflictFile {
                path: f.name.clone(),
                mode: f.mode,
                user: f.user.clone(),
                group: f.group.clone(),
                linkto: f.linkto.clone(),
                md5: f.md5.clone(),
                size: f.size,
            })
            .collect();
        let key = binary_source_key(pkg);
        if !self.builds.contains_key(&key) {
            self.order.push(key.clone());
        }
        self.builds.entry(key).or_default().push(ConflictPackage {
            name: pkg.name.clone(),
            arch: pkg.arch.clone(),
            identities,
            conflict_exprs,
            obsolete_exprs,
            files,
        });
    }

    fn after_checks(&mut self, _config: &Config, out: &mut Filter) {
        for key in &self.order {
            if !self.sources.contains(key) {
                continue;
            }
            let packages = &self.builds[key];
            for clash in build_clashes(packages) {
                let arch = clash.first_arch.as_str();
                out.add_info(make_finding(
                    &clash.first,
                    arch,
                    Level::Warning,
                    "cross-package-file-conflict",
                    vec![
                        clash.path,
                        format!("also shipped by {}", clash.second),
                        format!("({})", clash.detail),
                    ],
                    None,
                ));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    fn fixture_pkg(name: &str, files: Vec<PkgFile>) -> Pkg {
        let mut pkg = Pkg::open_no_extract(
            &Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm"),
        )
        .expect("open fixture pkg header");
        pkg.name = name.to_string();
        pkg.arch = "x86_64".to_string();
        pkg.files = files;
        pkg
    }

    fn fixture_src() -> Pkg {
        let mut pkg = fixture_pkg("fcprobe", Vec::new());
        pkg.is_source = true;
        pkg
    }

    fn file(name: &str, mode: u32, md5: &str) -> PkgFile {
        PkgFile {
            name: name.to_string(),
            mode,
            user: "root".to_string(),
            group: "root".to_string(),
            md5: Some(md5.to_string()),
            size: Some(10),
            ..Default::default()
        }
    }

    fn run(pkgs: Vec<Pkg>) -> Vec<String> {
        let config = Config::default();
        let mut check = FileConflictsCheck::new(&config);
        let mut out = Filter::new(&config, crate::color::Color::for_tty(false)).expect("filter");
        for pkg in &pkgs {
            check.check(pkg, &config, &mut out);
        }
        check.after_checks(&config, &mut out);
        out.results()
            .iter()
            .map(|(a, b)| format!("{a} {b}"))
            .collect()
    }

    #[test]
    fn differing_digest_same_path_clashes() {
        let infos = run(vec![
            fixture_src(),
            fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]),
            fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]),
        ]);
        assert_eq!(infos.len(), 1, "{infos:?}");
        assert!(infos[0].contains("cross-package-file-conflict"));
    }

    #[test]
    fn identical_entries_coown() {
        let infos = run(vec![
            fixture_src(),
            fixture_pkg("a", vec![file("/usr/share/x", 0o100644, "aaa")]),
            fixture_pkg("b", vec![file("/usr/share/x", 0o100644, "aaa")]),
        ]);
        assert!(infos.is_empty(), "{infos:?}");
    }

    #[test]
    fn shared_directories_and_ghosts_are_exempt() {
        let mut ghost = file("/usr/bin/x", 0o100755, "bbb");
        ghost.flags = crate::pkg::pkgfile::RPMFILE_GHOST;
        let infos = run(vec![
            fixture_src(),
            fixture_pkg(
                "a",
                vec![
                    file("/usr/share/x", 0o40755, ""),
                    file("/usr/bin/x", 0o100755, "aaa"),
                ],
            ),
            fixture_pkg("b", vec![file("/usr/share/x", 0o40700, ""), ghost]),
        ]);
        assert!(infos.is_empty(), "{infos:?}");
    }

    #[test]
    fn declared_conflicts_pair_is_exempt() {
        let mut b = fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]);
        b.conflicts.push(crate::pkg::dep::DepInfo {
            name: "a".to_string(),
            flags: 0,
            epoch: None,
            version: None,
            release: None,
        });
        let infos = run(vec![
            fixture_src(),
            fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]),
            b,
        ]);
        assert!(infos.is_empty(), "{infos:?}");
    }

    fn dep(name: &str) -> crate::pkg::dep::DepInfo {
        crate::pkg::dep::DepInfo {
            name: name.to_string(),
            flags: 0,
            epoch: None,
            // Version constraints do not narrow the exemption.
            version: Some("1.0".to_string()),
            release: None,
        }
    }

    #[test]
    fn declared_pair_exemption_families() {
        let clash_a = || fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]);
        let clash_b = || fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]);
        // Conflicts: resolves through Provides:.
        let mut a = clash_a();
        a.provides.push(dep("virtual-thing"));
        let mut b = clash_b();
        b.conflicts.push(dep("virtual-thing"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // otherproviders(X) unwraps to the provided capability.
        let mut a = clash_a();
        a.provides.push(dep("virtual-thing"));
        let mut b = clash_b();
        b.conflicts.push(dep("otherproviders(virtual-thing)"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // Arch qualifiers are decoration on either side.
        for (provides, conflicts) in [
            ("virtual(x86-64)", "virtual"),
            ("virtual", "virtual(x86-64)"),
        ] {
            let mut a = clash_a();
            a.provides.push(dep(provides));
            let mut b = clash_b();
            b.conflicts.push(dep(conflicts));
            assert!(
                run(vec![fixture_src(), a, b]).is_empty(),
                "{provides} vs {conflicts}"
            );
        }
        // Namespace qualifiers are not decoration.
        let mut a = clash_a();
        a.provides.push(dep("perl(Foo)"));
        let mut b = clash_b();
        b.conflicts.push(dep("perl"));
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
        // Obsoletes: matches the package name, either direction.
        let mut b = clash_b();
        b.obsoletes.push(dep("a"));
        assert!(run(vec![fixture_src(), clash_a(), b]).is_empty());
        let mut a = clash_a();
        a.obsoletes.push(dep("b"));
        assert!(run(vec![fixture_src(), a, clash_b()]).is_empty());
        // Obsoletes: does not resolve through Provides:.
        let mut a = clash_a();
        a.provides.push(dep("virtual-thing"));
        let mut b = clash_b();
        b.obsoletes.push(dep("virtual-thing"));
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
    }

    #[test]
    fn rich_conflicts_preserve_expression_semantics() {
        let clash_a = || fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]);
        let clash_b = || fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]);
        // (b and c): b alone can co-install with a, so the clash fires;
        // b also providing c makes the pair alone excluded.
        let mut a = clash_a();
        a.conflicts.push(dep("(b and c)"));
        assert_eq!(
            run(vec![
                fixture_src(),
                {
                    let mut a2 = clash_a();
                    a2.conflicts.clone_from(&a.conflicts);
                    a2
                },
                clash_b()
            ])
            .len(),
            1
        );
        let mut b = clash_b();
        b.provides.push(dep("c"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // (b or c): b alone satisfies the expression.
        let mut a = clash_a();
        a.conflicts.push(dep("(b or c)"));
        assert!(run(vec![fixture_src(), a, clash_b()]).is_empty());
        // Nested: ((b and c) or d) needs c or d beside b.
        let mut a = clash_a();
        a.conflicts.push(dep("((b and c) or d)"));
        assert_eq!(
            run(vec![
                fixture_src(),
                {
                    let mut a2 = clash_a();
                    a2.conflicts.clone_from(&a.conflicts);
                    a2
                },
                clash_b()
            ])
            .len(),
            1
        );
        let mut b = clash_b();
        b.provides.push(dep("d"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // If: condition and consequence both from b excludes;
        // the consequence alone does not.
        let mut a = clash_a();
        a.conflicts.push(dep("(b if c)"));
        assert_eq!(run(vec![fixture_src(), a, clash_b()]).len(), 1);
        let mut a = clash_a();
        a.conflicts.push(dep("(b if c)"));
        let mut b = clash_b();
        b.provides.push(dep("c"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // Unless: a third package carrying c lifts it, so the
        // pair alone is never exempt.
        let mut a = clash_a();
        a.conflicts.push(dep("(b unless c)"));
        assert_eq!(run(vec![fixture_src(), a, clash_b()]).len(), 1);
        // Without is per-provider set subtraction, not unless:
        // b provides b but not c, so b matches even beside a
        // third package carrying c and the pair is exempt; b
        // itself also providing c no longer matches, so the
        // clash fires.
        let mut a = clash_a();
        a.conflicts.push(dep("(b without c)"));
        assert!(run(vec![fixture_src(), a, clash_b()]).is_empty());
        let mut a = clash_a();
        a.conflicts.push(dep("(b without c)"));
        let mut b = clash_b();
        b.provides.push(dep("c"));
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
        // The subtraction tests the whole right arm against the
        // same provider: (b without (c or d)) stops matching
        // when b carries either, (b without (c and d)) only
        // when b carries both.
        for (expr, provides, exempt) in [
            ("(b without (c or d))", vec![], true),
            ("(b without (c or d))", vec!["d"], false),
            ("(b without (c and d))", vec!["c"], true),
            ("(b without (c and d))", vec!["c", "d"], false),
        ] {
            let mut a = clash_a();
            a.conflicts.push(dep(expr));
            let mut b = clash_b();
            for name in provides {
                b.provides.push(dep(name));
            }
            assert_eq!(run(vec![fixture_src(), a, b]).is_empty(), exempt, "{expr}");
        }
        // With requires one provider for both arms: a providing
        // x and b providing only y is split across the pair, so
        // neither package matches (x with y) and the clash
        // fires; b providing both arms exempts the pair.
        let mut a = clash_a();
        a.provides.push(dep("x"));
        a.conflicts.push(dep("(x with y)"));
        let mut b = clash_b();
        b.provides.push(dep("y"));
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
        let mut a = clash_a();
        a.provides.push(dep("x"));
        a.conflicts.push(dep("(x with y)"));
        let mut b = clash_b();
        b.provides.push(dep("x"));
        b.provides.push(dep("y"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // One arm alone from b is not a combined provider.
        let mut a = clash_a();
        a.conflicts.push(dep("(x with y)"));
        let mut b = clash_b();
        b.provides.push(dep("x"));
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
        // Per-provider matching holds nested inside and/or and
        // for a compound arm: split arms never combine across
        // the pair, combined arms exempt.
        let mut a = clash_a();
        a.provides.push(dep("x"));
        a.conflicts.push(dep("((x with y) and b)"));
        let mut b = clash_b();
        b.provides.push(dep("y"));
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
        let mut a = clash_a();
        a.provides.push(dep("x"));
        a.conflicts.push(dep("((x with y) or d)"));
        let mut b = clash_b();
        b.provides.push(dep("x"));
        b.provides.push(dep("y"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        let mut a = clash_a();
        a.conflicts.push(dep("((b without c) or d)"));
        assert!(run(vec![fixture_src(), a, clash_b()]).is_empty());
        let mut a = clash_a();
        a.conflicts.push(dep("((x or y) with z)"));
        let mut b = clash_b();
        b.provides.push(dep("y"));
        b.provides.push(dep("z"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        let mut a = clash_a();
        a.provides.push(dep("y"));
        a.conflicts.push(dep("((x or y) with z)"));
        let mut b = clash_b();
        b.provides.push(dep("z"));
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
        // otherproviders(X) inside with still needs the other
        // package to be the combined provider.
        let mut a = clash_a();
        a.provides.push(dep("x"));
        a.provides.push(dep("y"));
        a.conflicts.push(dep("(otherproviders(x) with y)"));
        let mut b = clash_b();
        b.provides.push(dep("y"));
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
        let mut a = clash_a();
        a.provides.push(dep("x"));
        a.provides.push(dep("y"));
        a.conflicts.push(dep("(otherproviders(x) with y)"));
        let mut b = clash_b();
        b.provides.push(dep("x"));
        b.provides.push(dep("y"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // Rich provides credit only unconditional arms: providing
        // (c or d) does not make b answer to c; (c and d) does.
        let mut a = clash_a();
        a.conflicts.push(dep("c"));
        let mut b = clash_b();
        b.provides.push(dep("(c or d)"));
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
        let mut a = clash_a();
        a.conflicts.push(dep("c"));
        let mut b = clash_b();
        b.provides.push(dep("(c and d)"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // otherproviders(X) unwraps inside a rich expression too.
        let mut a = clash_a();
        a.conflicts
            .push(dep("(otherproviders(virtual-thing) and c)"));
        let mut b = clash_b();
        b.provides.push(dep("virtual-thing"));
        assert_eq!(
            run(vec![
                fixture_src(),
                {
                    let mut a2 = clash_a();
                    a2.conflicts.clone_from(&a.conflicts);
                    a2
                },
                {
                    let mut b2 = clash_b();
                    b2.provides.clone_from(&b.provides);
                    b2
                }
            ])
            .len(),
            1
        );
        b.provides.push(dep("c"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // Rich Obsoletes: same semantics, name-only matching,
        // including per-provider with/without: (a with b) is
        // split across the pair and exempts nothing, while
        // (a without c) matches a itself.
        let mut b = clash_b();
        b.obsoletes.push(dep("(a and c)"));
        assert_eq!(run(vec![fixture_src(), clash_a(), b]).len(), 1);
        let mut b = clash_b();
        b.obsoletes.push(dep("(a or c)"));
        assert!(run(vec![fixture_src(), clash_a(), b]).is_empty());
        let mut b = clash_b();
        b.obsoletes.push(dep("(a with b)"));
        assert_eq!(run(vec![fixture_src(), clash_a(), b]).len(), 1);
        let mut b = clash_b();
        b.obsoletes.push(dep("(a without c)"));
        assert!(run(vec![fixture_src(), clash_a(), b]).is_empty());
    }

    #[test]
    fn self_provided_arms_exempt() {
        let clash_a = || fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]);
        let clash_b = || fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]);
        // (b and c) with a itself providing c: every install set
        // holding a+b triggers the conflict, so the pair is exempt.
        let mut a = clash_a();
        a.conflicts.push(dep("(b and c)"));
        a.provides.push(dep("c"));
        assert!(run(vec![fixture_src(), a, clash_b()]).is_empty());
        // (b if c) with a providing the condition: same.
        let mut a = clash_a();
        a.conflicts.push(dep("(b if c)"));
        a.provides.push(dep("c"));
        assert!(run(vec![fixture_src(), a, clash_b()]).is_empty());
        // (b or c) with a providing c is satisfied by a alone: b
        // contributes nothing, so the clash still fires.
        let mut a = clash_a();
        a.conflicts.push(dep("(b or c)"));
        a.provides.push(dep("c"));
        assert_eq!(run(vec![fixture_src(), a, clash_b()]).len(), 1);
        // An expression a satisfies entirely on its own never
        // exempts an unrelated pair.
        let mut a = clash_a();
        a.conflicts.push(dep("(c and d)"));
        a.provides.push(dep("c"));
        a.provides.push(dep("d"));
        assert_eq!(run(vec![fixture_src(), a, clash_b()]).len(), 1);
        // unless stays non-exempting even when a provides the
        // lifting arm: the pair can co-install beside a third
        // package carrying c. Without is per-provider: b
        // provides b but not c, so a providing c changes
        // nothing and the pair is exempt.
        let mut a = clash_a();
        a.conflicts.push(dep("(b unless c)"));
        a.provides.push(dep("c"));
        assert_eq!(run(vec![fixture_src(), a, clash_b()]).len(), 1);
        let mut a = clash_a();
        a.conflicts.push(dep("(b without c)"));
        a.provides.push(dep("c"));
        assert!(run(vec![fixture_src(), a, clash_b()]).is_empty());
        // A with/without expression a satisfies entirely on its
        // own exempts nothing: b contributes nothing.
        let mut a = clash_a();
        a.conflicts.push(dep("(x with y)"));
        a.provides.push(dep("x"));
        a.provides.push(dep("y"));
        assert_eq!(run(vec![fixture_src(), a, clash_b()]).len(), 1);
        let mut a = clash_a();
        a.conflicts.push(dep("(x without y)"));
        a.provides.push(dep("x"));
        assert_eq!(run(vec![fixture_src(), a, clash_b()]).len(), 1);
    }

    #[test]
    fn otherproviders_matches_only_the_other_package() {
        let clash_a = || fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]);
        let clash_b = || fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]);
        // Plain, canonical: b provides the capability and conflicts
        // otherproviders of it; a also providing it excludes the pair.
        let mut a = clash_a();
        a.provides.push(dep("virtual-thing"));
        let mut b = clash_b();
        b.provides.push(dep("virtual-thing"));
        b.conflicts.push(dep("otherproviders(virtual-thing)"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // Plain, mirror: only the declaring package provides it, so
        // otherproviders is unsatisfied and the clash fires.
        let mut b = clash_b();
        b.provides.push(dep("virtual-thing"));
        b.conflicts.push(dep("otherproviders(virtual-thing)"));
        assert_eq!(run(vec![fixture_src(), clash_a(), b]).len(), 1);
        // Rich, exempt: a provides c and conflicts
        // (otherproviders(c) and b); b also providing c excludes.
        let mut a = clash_a();
        a.provides.push(dep("c"));
        a.conflicts.push(dep("(otherproviders(c) and b)"));
        let mut b = clash_b();
        b.provides.push(dep("c"));
        assert!(run(vec![fixture_src(), a, b]).is_empty());
        // Rich, mirror: b does not provide c, so a's own c never
        // satisfies otherproviders(c) and the clash fires.
        let mut a = clash_a();
        a.provides.push(dep("c"));
        a.conflicts.push(dep("(otherproviders(c) and b)"));
        assert_eq!(run(vec![fixture_src(), a, clash_b()]).len(), 1);
    }

    #[test]
    fn deep_flat_conflicts_chain_fires_without_crashing() {
        // A flat `with` chain has no parenthesis depth; past the
        // parser budget it degrades to an opaque leaf that matches
        // nothing, so the clash fires instead of overflowing.
        let names: Vec<String> = std::iter::once("b".to_string())
            .chain((0..2000).map(|i| format!("c{i}")))
            .collect();
        let mut a = fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]);
        a.conflicts
            .push(dep(&format!("({})", names.join(" with "))));
        let b = fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]);
        assert_eq!(run(vec![fixture_src(), a, b]).len(), 1);
    }

    #[test]
    fn alternatives_paths_are_exempt() {
        let mut link = file("/usr/bin/editor", 0o120777, "");
        link.linkto = "/etc/alternatives/editor".to_string();
        let mut other = file("/usr/bin/editor", 0o120777, "");
        other.linkto = "/etc/alternatives/editor2".to_string();
        let infos = run(vec![
            fixture_src(),
            fixture_pkg("a", vec![link]),
            fixture_pkg("b", vec![other]),
        ]);
        assert!(infos.is_empty(), "{infos:?}");
    }

    #[test]
    fn same_name_and_partial_input_are_silent() {
        let clash = vec![
            fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]),
            fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "bbb")]),
        ];
        let mut with_src = vec![fixture_src()];
        with_src.extend(clash);
        assert!(run(with_src).is_empty());
        // No source package: partial input stays silent.
        let infos = run(vec![
            fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]),
            fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]),
        ]);
        assert!(infos.is_empty(), "{infos:?}");
    }

    #[test]
    fn symlink_target_and_mode_clash() {
        let mut link = file("/usr/lib/libx.so", 0o120777, "");
        link.linkto = "libx.so.1".to_string();
        let mut other = file("/usr/lib/libx.so", 0o120777, "");
        other.linkto = "libx.so.2".to_string();
        let infos = run(vec![
            fixture_src(),
            fixture_pkg("a", vec![link]),
            fixture_pkg("b", vec![other]),
        ]);
        assert_eq!(infos.len(), 1, "{infos:?}");
    }

    #[test]
    fn cross_arch_pairs_are_not_judged() {
        let mut b = fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]);
        b.arch = "aarch64".to_string();
        let infos = run(vec![
            fixture_src(),
            fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]),
            b,
        ]);
        assert!(infos.is_empty(), "{infos:?}");
        assert!(arch_compatible("x86_64_v3", "x86_64"));
        assert!(arch_compatible("x86_64", "i586"));
        assert!(!arch_compatible("x86_64", "aarch64"));
    }

    #[test]
    fn baselibs_synthetic_pairs_are_exempt() {
        let mut native64 = fixture_pkg("foo", vec![file("/usr/lib/libx.so", 0o100755, "bbb")]);
        native64.arch = "s390x".to_string();
        let mut baselibs =
            fixture_pkg("foo-64bit", vec![file("/usr/lib/libx.so", 0o100755, "aaa")]);
        baselibs.arch = "s390".to_string();
        let infos = run(vec![fixture_src(), baselibs, native64]);
        assert!(infos.is_empty(), "{infos:?}");
    }

    #[test]
    fn qualifier_strip_is_arch_only() {
        assert_eq!(strip_arch_qualifier("virtual(x86-64)"), "virtual");
        assert_eq!(strip_arch_qualifier("perl(Foo)"), "perl(Foo)");
        assert_eq!(strip_arch_qualifier("pkgconfig(x)"), "pkgconfig(x)");
    }

    #[test]
    fn one_sided_alternatives_still_clashes() {
        let mut link = file("/usr/bin/editor", 0o120777, "");
        link.linkto = "/etc/alternatives/editor".to_string();
        let infos = run(vec![
            fixture_src(),
            fixture_pkg("a", vec![link]),
            fixture_pkg("b", vec![file("/usr/bin/editor", 0o100755, "bbb")]),
        ]);
        assert_eq!(infos.len(), 1, "{infos:?}");
    }

    #[test]
    fn baselibs_table_and_negative() {
        for (baselibs, host, native) in [
            ("foo-32bit", "x86_64", "i586"),
            ("foo-32bit", "s390x", "s390"),
            ("foo-32bit", "ppc64", "ppc"),
            ("foo-32bit", "aarch64", "armv6hl"),
            ("foo-64bit", "s390", "s390x"),
            ("foo-64bit", "ppc", "ppc64"),
            ("foo-64bit", "i586", "x86_64_v3"),
            ("foo-32bit", "x86_64_v3", "i586"),
            ("foo-32bit", "x86_64", "i686"),
            ("foo-32bit", "aarch64", "armv7hl"),
            ("foo-64bit", "armv7hl", "aarch64"),
            ("foo-64bit", "i686", "x86_64"),
        ] {
            let mut a = fixture_pkg(baselibs, vec![file("/usr/lib/libx.so", 0o100755, "aaa")]);
            a.arch = host.to_string();
            let mut b = fixture_pkg("foo", vec![file("/usr/lib/libx.so", 0o100755, "bbb")]);
            b.arch = native.to_string();
            let infos = run(vec![fixture_src(), a, b]);
            assert!(infos.is_empty(), "{baselibs} {host} {native}: {infos:?}");
        }
        // Not a synthetic pair: same-arch foo-64bit still judged.
        let infos = run(vec![
            fixture_src(),
            fixture_pkg("foo-64bit", vec![file("/usr/lib/libx.so", 0o100755, "aaa")]),
            fixture_pkg("foo", vec![file("/usr/lib/libx.so", 0o100755, "bbb")]),
        ]);
        assert_eq!(infos.len(), 1, "{infos:?}");
        assert_eq!(strip_arch_qualifier("virtual(riscv-64)"), "virtual");
        assert_eq!(
            strip_arch_qualifier("libfoo.so.1()(64bit)"),
            "libfoo.so.1()(64bit)"
        );
    }

    #[test]
    fn mixed_arch_clash_attributes_first_package_arch() {
        let mut a = fixture_pkg("a", vec![file("/usr/bin/x", 0o100755, "aaa")]);
        a.arch = "i586".to_string();
        let infos = run(vec![
            fixture_src(),
            a,
            fixture_pkg("b", vec![file("/usr/bin/x", 0o100755, "bbb")]),
        ]);
        assert_eq!(infos.len(), 1, "{infos:?}");
        assert!(infos[0].contains("a.i586"), "{infos:?}");
        // Same-arch foo-32bit is not a synthetic pair.
        let infos = run(vec![
            fixture_src(),
            fixture_pkg("foo-32bit", vec![file("/usr/lib/libx.so", 0o100755, "aaa")]),
            fixture_pkg("foo", vec![file("/usr/lib/libx.so", 0o100755, "bbb")]),
        ]);
        assert_eq!(infos.len(), 1, "{infos:?}");
    }
}
