//! Partition invariance for cross-package checks (issue #1627).
//!
//! The binary-level `-j` guard (`parallel_output_matches_sequential`)
//! compares whole runs, but it cannot force a particular split of
//! packages across workers: `run_tasks` hands tasks to workers through
//! a shared channel, so the split is timing-dependent and a leaking
//! check can pass the guard for years. These tests run the same batch
//! through the same `Lint::replay` + `after_checks` path with a fixed
//! assignment of packages to workers, and assert byte-identical
//! rendered output for every assignment: all-on-one-worker,
//! one-per-worker, and an uneven split.
//!
//! Each set also pins the verdict itself: the firing arm must produce
//! exactly the listed findings, and the silent arm must produce none,
//! so a check that stops firing (or starts firing spuriously) fails
//! here rather than silently passing the invariance comparison.
//!
//! `stateful_checks_are_listed` is the step-4 guard: any check that
//! overrides `after_checks` must have a set here, so a new stateful
//! check cannot land without partition coverage.

use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;

use crate::check;
use crate::check::Check;
use crate::color::Color;
use crate::lint::Lint;
use crate::worker::Task;

/// One guarded case: the check under test, the fixture RPMs (paths
/// relative to `tests/parity/`), the finding lines that must appear,
/// and the total rendered line count (which pins "no other findings").
/// A set whose verdict depends on the system dictionary must list its
/// `spelling-error` line in `contains`: the bare-checkout skip below
/// keys on that id.
struct Set {
    check: &'static str,
    fixtures: &'static [&'static str],
    contains: &'static [&'static str],
    lines: usize,
}

const SETS: &[Set] = &[
    // FilesCheck: the -lang package's relative symlink dangles on its
    // own (info level) and stays quiet with its -main sibling.
    Set {
        check: "FilesCheck",
        fixtures: &["pkg/inputs/dangling-session-lang-1.0-1.noarch.rpm"],
        contains: &[
            "dangling-session-lang.noarch: I: dangling-relative-symlink /usr/share/dangling-session/de/figure.txt ../C/figure.txt",
        ],
        lines: 1,
    },
    Set {
        check: "FilesCheck",
        fixtures: &[
            "pkg/inputs/dangling-session-main-1.0-1.noarch.rpm",
            "pkg/inputs/dangling-session-lang-1.0-1.noarch.rpm",
        ],
        contains: &[],
        lines: 0,
    },
    // LibraryDependencyCheck: the captured libdep-devel case fires on
    // its own; the libdepprobe pair fires on the devel alone and stays
    // quiet once the sibling ships the versioned target (the devel
    // requires the sibling by name, which credits the link).
    Set {
        check: "LibraryDependencyCheck",
        fixtures: &["cases/libdep-devel/input/libdep-devel-1.0-1.aarch64.rpm"],
        contains: &["libdep-devel.aarch64: W: no-library-dependency-for /usr/lib64/libdep.so.1"],
        lines: 1,
    },
    Set {
        check: "LibraryDependencyCheck",
        fixtures: &["pkg/inputs/libdepprobe-devel-1.0-1.noarch.rpm"],
        contains: &[
            "libdepprobe-devel.noarch: W: no-library-dependency-for /usr/lib64/libdepprobe.so.1",
        ],
        lines: 1,
    },
    Set {
        check: "LibraryDependencyCheck",
        fixtures: &[
            "pkg/inputs/libdepprobe-1.0-1.noarch.rpm",
            "pkg/inputs/libdepprobe-devel-1.0-1.noarch.rpm",
        ],
        contains: &[],
        lines: 0,
    },
    // TagsCheck: the obsoleted name is provided by no package in the run.
    // (The bare baseline does not know the MIT license, so the package
    // also carries the invalid-license pair; the distro config would
    // suppress those two lines, but the guard runs on the baseline.)
    Set {
        check: "TagsCheck",
        fixtures: &["pkg/inputs/tags-emission-pins-obsolete-1.0-1.noarch.rpm"],
        contains: &[
            "tags-emission-pins-obsolete.noarch: W: obsolete-not-provided tags-old-pin",
            "tags-emission-pins-obsolete.noarch: I: invalid-license-spellcheck MIT: MIT, MIT-0, MIT-Wu",
            "tags-emission-pins-obsolete.noarch: E: invalid-license MIT",
        ],
        lines: 3,
    },
    // TagsCheck spelling: the Summary names rpmcrab, which the
    // dictionary flags. The -bin subpackage ships an executable program
    // of that name, which credits the candidate. The spelling line is
    // pinned by its prefix, not verbatim: the suggestion list comes
    // from spellbook's ngram suggester, whose order is not
    // reproducible across processes (issue #688) — the partition
    // comparison itself pins the full line within a run.
    Set {
        check: "TagsCheck",
        fixtures: &["pkg/inputs/spellprobe-1.0-1.noarch.rpm"],
        contains: &[
            "spellprobe.noarch: W: spelling-error Summary(C) rpmcrab",
            "spellprobe.noarch: I: invalid-license-spellcheck MIT: MIT, MIT-0, MIT-Wu",
            "spellprobe.noarch: E: invalid-license MIT",
        ],
        lines: 3,
    },
    Set {
        check: "TagsCheck",
        fixtures: &[
            "pkg/inputs/spellprobe-1.0-1.noarch.rpm",
            "pkg/inputs/spellprobe-bin-1.0-1.noarch.rpm",
        ],
        contains: &[
            "spellprobe.noarch: I: invalid-license-spellcheck MIT: MIT, MIT-0, MIT-Wu",
            "spellprobe-bin.noarch: I: invalid-license-spellcheck MIT: MIT, MIT-0, MIT-Wu",
            "spellprobe.noarch: E: invalid-license MIT",
            "spellprobe-bin.noarch: E: invalid-license MIT",
        ],
        lines: 4,
    },
    // BinariesCheck: the undefined-symbol line lists all 226 symbols,
    // so it is pinned by its prefix plus the total line count, not
    // verbatim — the partition comparison itself pins the full line.
    // The count is the hermetic one: rendered() builds this check
    // through its test entry point, with empty system libraries.
    Set {
        check: "BinariesCheck",
        fixtures: &["cases/liblto21/input/libLTO21-21.1.8-9.2.aarch64.rpm"],
        contains: &[
            "libLTO21.aarch64: W: undefined-non-weak-symbol /usr/lib64/libLTO.so.21.1 (226 undefined symbols:",
            "libLTO21.aarch64: E: shlib-policy-name-error SONAME: libLTO.so.21.1 (/usr/lib64/libLTO.so.21.1), expected package suffix: 21_1",
        ],
        lines: 2,
    },
    Set {
        check: "BinariesCheck",
        fixtures: &["pkg/inputs/fcprobe-1-1.noarch.rpm"],
        contains: &[],
        lines: 0,
    },
    // CMakeConfigCheck: the export file names two imported locations,
    // the first provided by the sibling lib, the second by no package;
    // without the source RPM the gate stays shut and nothing fires.
    Set {
        check: "CMakeConfigCheck",
        fixtures: &[
            "pkg/inputs/cmakeprobe-1.0-1.src.rpm",
            "pkg/inputs/cmakeprobe-1.0-1.noarch.rpm",
            "pkg/inputs/cmakeprobe-devel-1.0-1.noarch.rpm",
        ],
        contains: &[
            "cmakeprobe-devel.noarch: W: cmake-dangling-imported-location /usr/lib64/cmake/CMakeProbe/CMakeProbeTargets.cmake /usr/lib/libmissing.so (1 of 2 missing)",
        ],
        lines: 1,
    },
    Set {
        check: "CMakeConfigCheck",
        fixtures: &[
            "pkg/inputs/cmakeprobe-1.0-1.noarch.rpm",
            "pkg/inputs/cmakeprobe-devel-1.0-1.noarch.rpm",
        ],
        contains: &[],
        lines: 0,
    },
    // FileConflictsCheck: both subpackages ship the shared path with
    // differing modes, so the source-complete verdict fires once;
    // without the source RPM the gate stays shut and nothing fires.
    Set {
        check: "FileConflictsCheck",
        fixtures: &[
            "pkg/inputs/conflictprobe-1.0-1.src.rpm",
            "pkg/inputs/conflictprobe-1.0-1.noarch.rpm",
            "pkg/inputs/conflictprobe-devel-1.0-1.noarch.rpm",
        ],
        contains: &[
            "conflictprobe.noarch: W: cross-package-file-conflict /usr/share/conflictprobe/shared.txt also shipped by conflictprobe-devel (mode 100644 vs 100600)",
        ],
        lines: 1,
    },
    Set {
        check: "FileConflictsCheck",
        fixtures: &[
            "pkg/inputs/conflictprobe-1.0-1.noarch.rpm",
            "pkg/inputs/conflictprobe-devel-1.0-1.noarch.rpm",
        ],
        contains: &[],
        lines: 0,
    },
    // PkgConfigCheck: the bar.pc token is covered only by a versioned
    // soname, so it fires; foo.pc is covered by the unversioned link.
    // Without the source RPM the gate stays shut and nothing fires.
    Set {
        check: "PkgConfigCheck",
        fixtures: &[
            "pkg/inputs/pkgconfigprobe-1.0-1.src.rpm",
            "pkg/inputs/pkgconfigprobe-1.0-1.noarch.rpm",
            "pkg/inputs/pkgconfigprobe-devel-1.0-1.noarch.rpm",
        ],
        contains: &[
            "pkgconfigprobe-devel.noarch: W: pkgconfig-dangling-library /usr/lib64/pkgconfig/bar.pc -lbar",
        ],
        lines: 1,
    },
    Set {
        check: "PkgConfigCheck",
        fixtures: &[
            "pkg/inputs/pkgconfigprobe-1.0-1.noarch.rpm",
            "pkg/inputs/pkgconfigprobe-devel-1.0-1.noarch.rpm",
        ],
        contains: &[],
        lines: 0,
    },
    // MenuXDGCheck: the credited desktop stays quiet while the missing
    // one fires both findings; without the source RPM the gate stays
    // shut and the sibling credit is ignored, so both desktops fire.
    Set {
        check: "MenuXDGCheck",
        fixtures: &[
            "pkg/inputs/menuprobe-1.0-1.src.rpm",
            "pkg/inputs/menuprobe-1.0-1.noarch.rpm",
            "pkg/inputs/menuprobe-app-1.0-1.noarch.rpm",
        ],
        contains: &[
            "menuprobe-app.noarch: W: desktopfile-without-binary /usr/share/applications/menuprobe-missing.desktop menuprobe-missing",
            "menuprobe-app.noarch: W: desktopfile-icon-not-found /usr/share/applications/menuprobe-missing.desktop /usr/share/icons/hicolor/48x48/apps/missing.png",
        ],
        lines: 2,
    },
    Set {
        check: "MenuXDGCheck",
        fixtures: &[
            "pkg/inputs/menuprobe-1.0-1.noarch.rpm",
            "pkg/inputs/menuprobe-app-1.0-1.noarch.rpm",
        ],
        contains: &[
            "menuprobe-app.noarch: W: desktopfile-without-binary /usr/share/applications/menuprobe-missing.desktop menuprobe-missing",
            "menuprobe-app.noarch: W: desktopfile-without-binary /usr/share/applications/menuprobe.desktop menuprobe-bin",
            "menuprobe-app.noarch: W: desktopfile-icon-not-found /usr/share/applications/menuprobe-missing.desktop /usr/share/icons/hicolor/48x48/apps/missing.png",
            "menuprobe-app.noarch: W: desktopfile-icon-not-found /usr/share/applications/menuprobe.desktop /usr/share/icons/hicolor/48x48/apps/menuprobe.png",
        ],
        lines: 4,
    },
    // SharedLibraryPolicyCheck: the lib ships a versioned shared
    // library, and the two -devel subpackages pair with it by name —
    // one without a versioned require (fires) and one with a versioned
    // require on the sibling (stays quiet). The mixed set carries both
    // arms at once; the silent set carries only the credited devel.
    Set {
        check: "SharedLibraryPolicyCheck",
        fixtures: &[
            "pkg/inputs/libslpprobe1-1.0-1.noarch.rpm",
            "pkg/inputs/libslpprobe-devel-1.0-1.noarch.rpm",
            "pkg/inputs/libslpprobe1-devel-1.0-1.noarch.rpm",
        ],
        contains: &["libslpprobe-devel.noarch: W: shlib-devel-unversioned-requires libslpprobe1"],
        lines: 1,
    },
    Set {
        check: "SharedLibraryPolicyCheck",
        fixtures: &[
            "pkg/inputs/libslpprobe1-1.0-1.noarch.rpm",
            "pkg/inputs/libslpprobe1-devel-1.0-1.noarch.rpm",
        ],
        contains: &[],
        lines: 0,
    },
    // SourceCheck: the source RPM carries a prebuilt binary as a
    // source, and the main binary package ships the same bytes — that
    // fires prebuilt-binary-shipped. The -false subpackage ships a
    // different binary whose bytes match no source, so it stays quiet
    // (the digest match is exact); without the source package at all,
    // nothing fires. The strange-permission and
    // prebuilt-binary-in-sources lines are the source package's own
    // per-package findings (rpm stores the spec as 640).
    Set {
        check: "SourceCheck",
        fixtures: &[
            "pkg/inputs/sourceprobe-1.0-1.src.rpm",
            "pkg/inputs/sourceprobe-1.0-1.noarch.rpm",
        ],
        contains: &[
            "sourceprobe.src: W: strange-permission sourceprobe.spec 640",
            "sourceprobe.noarch: W: prebuilt-binary-shipped /usr/bin/sourceprobe-true ELF binary from prebuilt-true",
            "sourceprobe.src: W: prebuilt-binary-in-sources prebuilt-true ELF binary",
        ],
        lines: 3,
    },
    Set {
        check: "SourceCheck",
        fixtures: &[
            "pkg/inputs/sourceprobe-1.0-1.src.rpm",
            "pkg/inputs/sourceprobe-false-1.0-1.noarch.rpm",
        ],
        contains: &[
            "sourceprobe.src: W: strange-permission sourceprobe.spec 640",
            "sourceprobe.src: W: prebuilt-binary-in-sources prebuilt-true ELF binary",
        ],
        lines: 2,
    },
    Set {
        check: "SourceCheck",
        fixtures: &["pkg/inputs/sourceprobe-1.0-1.noarch.rpm"],
        contains: &[],
        lines: 0,
    },
    // PythonCheck: the consumer's dist-info declares a requirement on
    // foo and the package Requires python3-bar, which no dist-info
    // accounts for — a leftover candidate. Its code imports barmod,
    // which nothing proves on its own; the provider's dist-info
    // attributes the barmod module to the bar distribution, which
    // suppresses the leftover.
    Set {
        check: "PythonCheck",
        fixtures: &["pkg/inputs/python3-pyprobe-consumer-1.0-1.noarch.rpm"],
        contains: &["python3-pyprobe-consumer.noarch: W: python-leftover-require python3-bar"],
        lines: 1,
    },
    Set {
        check: "PythonCheck",
        fixtures: &[
            "pkg/inputs/python3-pyprobe-consumer-1.0-1.noarch.rpm",
            "pkg/inputs/python3-bar-1.0-1.noarch.rpm",
        ],
        contains: &[],
        lines: 0,
    },
    // FileDigestCheck: missing-file judgement is deferred to
    // after_checks so the source spec can prove arch scope; the
    // overlay group in `rendered` makes the absent sibling a
    // pending judgement, so the partitions must merge scopes and
    // pending identically for the finding to land once.
    Set {
        check: "FileDigestCheck",
        fixtures: &[
            "pkg/inputs/sourceprobe-1.0-1.src.rpm",
            "pkg/inputs/sourceprobe-1.0-1.noarch.rpm",
        ],
        contains: &[
            "sourceprobe.noarch: E: probe-whitelisted-file-missing /usr/bin/sourceprobe-gone",
        ],
        lines: 1,
    },
];

/// The worker assignments the guard runs, for `n` tasks: all on one
/// worker, one per worker, and (when there is room for one) an uneven
/// split. Assignments that coincide are deduplicated.
fn assignments(n: usize) -> Vec<Vec<Vec<usize>>> {
    let mut out = vec![
        vec![(0..n).collect::<Vec<usize>>()],
        (0..n).map(|i| vec![i]).collect(),
    ];
    if n >= 3 {
        out.push(vec![vec![0], (1..n).collect()]);
    }
    out.dedup();
    out
}

/// Run one batch under one assignment and return the rendered findings.
///
/// The config is the bundled baseline (`load_bundled`), the same
/// baseline the binary uses with autoloading disabled — the convention
/// the binary CLI tests use — so no ambient config leaks in and the
/// verdicts match the binary's test runs.
fn rendered(set: &Set, assignment: &[Vec<usize>]) -> String {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/parity");
    let tasks: Vec<Task> = set
        .fixtures
        .iter()
        .map(|rel| Task::File(root.join(rel)))
        .collect();
    let mut config = crate::config::load_bundled();
    if set.check == "FileDigestCheck" {
        // The baseline carries no digest groups, so no pending
        // missing judgement could fire: overlay a group naming the
        // fixture package, with a present skip entry and an absent
        // sibling the judgement must report.
        let overlay: toml::Table = toml::from_str(
            "[FileDigestLocation.probe]\n\
             Locations = [\"/usr/bin\"]\n\
             NamePatterns = [\"sourceprobe-true\"]\n\
             [[FileDigestGroup]]\n\
             type = \"probe\"\n\
             package = \"sourceprobe\"\n\
             [[FileDigestGroup.digests]]\n\
             path = \"/usr/bin/sourceprobe-true\"\n\
             algorithm = \"skip\"\n\
             [[FileDigestGroup.digests]]\n\
             path = \"/usr/bin/sourceprobe-gone\"\n\
             algorithm = \"skip\"\n",
        )
        .expect("overlay config parses");
        for (key, value) in overlay {
            config.configuration.insert(key, value);
        }
        config.finalize().expect("overlay config finalizes");
    }
    // BinariesCheck resolves undefined symbols against the host's
    // system libraries through the production constructor, so the
    // undefined-symbol count is host-dependent (226 with no system
    // library to resolve against, 1 on a Linux host whose libraries
    // provide the rest). Its own test entry point pins empty system
    // libraries — the convention its unit tests use — so build it
    // that way and the count is the same on every host.
    let make_checks = || {
        if set.check == "BinariesCheck" {
            vec![
                Box::new(crate::checks::binaries::BinariesCheck::with_tool_dir(
                    &config, None,
                )) as Box<dyn Check>,
            ]
        } else {
            vec![
                check::build(set.check, &config)
                    .unwrap_or_else(|| panic!("unknown check {}", set.check)),
            ]
        }
    };
    let mut lint =
        Lint::new(config.clone(), make_checks(), Color::for_tty(false), 80).expect("Lint builds");
    lint.check_batch_partitioned(tasks, assignment, &make_checks, true);
    lint.filter().render_results(&config)
}

#[test]
fn partition_invariant_sets() {
    // The spelling check is silent without a system dictionary, so a
    // set pinning a spelling-error finding has nothing to pin on a
    // bare checkout — skip it. The guard uses the production
    // predicate directly (Spellchecker::new(), as TagsCheck builds
    // it), which is stricter than the binary CLI tests'
    // system_dictionary_installed existence check. CI installs the
    // pinned pair.
    let dictionary = crate::spellcheck::Spellchecker::new().is_some();
    for set in SETS {
        if !dictionary
            && set
                .contains
                .iter()
                .any(|line| line.contains("spelling-error"))
        {
            continue;
        }
        let mut first: Option<String> = None;
        for assignment in assignments(set.fixtures.len()) {
            let out = rendered(set, &assignment);
            match &first {
                None => first = Some(out),
                Some(prev) => assert_eq!(
                    out, *prev,
                    "{} over {:?}: partition {:?} differs",
                    set.check, set.fixtures, assignment
                ),
            }
        }
        let out = first.expect("at least one assignment");
        for line in set.contains {
            assert!(
                out.contains(line),
                "{} over {:?}: missing finding {line:?}\nrendered:\n{out}",
                set.check,
                set.fixtures
            );
        }
        assert_eq!(
            out.lines().count(),
            set.lines,
            "{} over {:?}: expected {} finding lines, got {}\nrendered:\n{out}",
            set.check,
            set.fixtures,
            set.lines,
            out.lines().count()
        );
    }
}

/// Step 4 of #1627: every check that overrides `after_checks` must
/// have a set above, and every set above must name a check that
/// overrides `after_checks` — so a new stateful check cannot land
/// without partition coverage, and a removed one cannot leave a
/// stale set behind.
#[test]
fn stateful_checks_are_listed() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/checks");
    let mut stateful: HashSet<String> = HashSet::new();
    for entry in fs::read_dir(&dir).expect("checks dir") {
        let path = entry.expect("dir entry").path();
        if path.extension().is_none_or(|e| e != "rs") {
            continue;
        }
        let text = fs::read_to_string(&path).expect("read check file");
        if !text
            .lines()
            .any(|l| l.trim_start().starts_with("fn after_checks(&mut self"))
        {
            continue;
        }
        let name = text
            .split("impl Check for ")
            .nth(1)
            .and_then(|rest| rest.split_whitespace().next())
            .unwrap_or_else(|| {
                panic!(
                    "{} overrides after_checks but has no `impl Check for`",
                    path.display()
                )
            });
        stateful.insert(name.to_string());
    }
    let listed: HashSet<String> = SETS.iter().map(|s| s.check.to_string()).collect();
    assert_eq!(
        stateful, listed,
        "checks overriding after_checks must exactly match the partition guard sets"
    );
}
