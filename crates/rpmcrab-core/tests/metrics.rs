//! The observability counters through a real `Lint` run: worker
//! dispatches and input opens land in the shared store, the
//! findings fields come from the filter, and the JSON report
//! carries the snapshot as `summary.metrics`.

use std::path::Path;

use rpmcrab_core::check::{Check, add_info};
use rpmcrab_core::color::Color;
use rpmcrab_core::config::Config;
use rpmcrab_core::filter::Filter;
use rpmcrab_core::level::Level;
use rpmcrab_core::lint::Lint;
use rpmcrab_core::metrics::MetricsSnapshot;
use rpmcrab_core::pkg::Pkg;
use rpmcrab_core::pkg::spec::SpecPkg;
use rpmcrab_core::worker::Task;

/// Emits one warning per package and one info from
/// `after_checks`, so every findings counter family moves.
struct Recorder;

impl Check for Recorder {
    fn name(&self) -> &'static str {
        "Recorder"
    }

    fn check_binary(&mut self, pkg: &Pkg, _config: &Config, out: &mut Filter) {
        add_info(out, Level::Warning, pkg, "recorder-found-something", &[]);
    }

    fn check_spec(&mut self, pkg: &SpecPkg, _config: &Config, out: &mut Filter) {
        out.add_info(rpmcrab_core::finding::Finding {
            level: Level::Error,
            check: "recorder-spec-error".to_string(),
            details: vec![],
            pkg_name: pkg.name.clone(),
            arch: None,
            line: None,
            filter_alias: None,
            class: None,
        });
    }

    fn after_checks(&mut self, _config: &Config, out: &mut Filter) {
        out.add_info(rpmcrab_core::finding::Finding {
            level: Level::Info,
            check: "recorder-after-checks".to_string(),
            details: vec![],
            pkg_name: "(none)".to_string(),
            arch: None,
            line: None,
            filter_alias: None,
            class: None,
        });
    }
}

fn corpus_rpm() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/parity/cases/llvm21-gold/input/llvm21-gold-21.1.8-9.2.aarch64.rpm")
        .canonicalize()
        .expect("corpus rpm is committed")
}

fn lint_with_recorder(config: Config) -> (Lint, impl Fn() -> Vec<Box<dyn Check>>) {
    let make_checks = || vec![Box::new(Recorder) as Box<dyn Check>];
    let lint = Lint::new(config, make_checks(), Color::for_tty(false), 80).expect("build Lint");
    (lint, make_checks)
}

#[test]
fn counters_cover_a_parallel_package_batch() {
    // `MissingCheck` is configured but never loaded; the
    // duplicate `Recorder` entry is the same check, not a skip.
    let config = Config {
        checks: vec![
            "Recorder".to_string(),
            "MissingCheck".to_string(),
            "Recorder".to_string(),
        ],
        ..Config::default()
    };
    let (mut lint, make_checks) = lint_with_recorder(config);
    let rpm = corpus_rpm();
    lint.check_batch(
        vec![Task::File(rpm.clone()), Task::File(rpm)],
        2,
        &make_checks,
        true,
    );
    assert_eq!(
        lint.metrics_snapshot(),
        MetricsSnapshot {
            // One dispatch per package, plus `after_checks`.
            checks_run: 3,
            checks_skipped: 1,
            packages_parsed: 2,
            specfiles_parsed: 0,
            parse_failures: 0,
            findings_error: 0,
            findings_warning: 2,
            findings_info: 1,
            findings_filtered: 0,
        }
    );
    // The bare store snapshot agrees on the counters it records
    // itself; only the findings fields are Lint-filled.
    let bare = lint.metrics().snapshot();
    assert_eq!(bare.checks_run, 3);
    assert_eq!(bare.packages_parsed, 2);
    assert_eq!(bare.findings_warning, 0);
}

#[test]
fn counters_cover_spec_inputs_and_parse_failures() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("probe.spec");
    std::fs::write(&spec, "Name: probe\nVersion: 1.0\n").unwrap();
    let (mut lint, make_checks) = lint_with_recorder(Config::default());
    lint.check_batch(
        vec![
            Task::File(spec),
            Task::File(dir.path().join("missing.spec")),
            Task::File(dir.path().join("missing.rpm")),
        ],
        1,
        &make_checks,
        false,
    );
    assert_eq!(
        lint.metrics_snapshot(),
        MetricsSnapshot {
            // Only the opened spec dispatched the check; the two
            // inputs that failed to open dispatched nothing.
            checks_run: 1,
            checks_skipped: 0,
            packages_parsed: 0,
            specfiles_parsed: 1,
            parse_failures: 2,
            findings_error: 1,
            findings_warning: 0,
            findings_info: 0,
            findings_filtered: 0,
        }
    );
}

#[test]
fn json_summary_carries_the_metrics_snapshot() {
    let (mut lint, make_checks) = lint_with_recorder(Config::default());
    lint.check_batch(vec![Task::File(corpus_rpm())], 1, &make_checks, true);
    let out = lint.render_report("json", "rpmlint", "2.10.0", 1, false, 0.1);
    let doc: serde_json::Value = serde_json::from_str(&out).expect("JSON report parses");
    assert_eq!(
        doc["summary"]["metrics"],
        lint.metrics_snapshot().json_value()
    );
    assert_eq!(doc["summary"]["metrics"]["checks_run"], 2);
    assert_eq!(doc["summary"]["metrics"]["packages_parsed"], 1);
    assert_eq!(doc["summary"]["metrics"]["findings_warning"], 1);
    // The summary's own counters and the metrics bundle agree.
    assert_eq!(
        doc["summary"]["warnings"],
        doc["summary"]["metrics"]["findings_warning"]
    );
}
