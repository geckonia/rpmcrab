//! Hot-path benchmarks for spec parsing, spec check execution,
//! and Python environment-marker evaluation.
//!
//! The fixture is a synthetic spec generated in this file (a
//! preamble with dependency tags, the script sections, a file
//! list, and a changelog), written once per size so the measured
//! code is the production entry points: `SpecPkg::open` (the
//! file read included, page-cache warm) plus the preamble
//! name-pattern scan for parsing, and
//! `SpecCheck::check_spec` for check execution. Mini-mode keeps
//! the check off the `rpm` subprocess path, so the number is the
//! Rust line scan, not a child process. Marker evaluation calls
//! the production PEP 508 evaluator over a fixed corpus.
//!
//! Informational for CI (not gated on absolute time), like the
//! sibling benchmarks in this directory.

use std::hint::black_box;
use std::path::PathBuf;

use criterion::{BatchSize, BenchmarkId, Criterion, criterion_group, criterion_main};
use rpmcrab_core::check::Check;
use rpmcrab_core::checks::python::evaluate_marker;
use rpmcrab_core::checks::spec::SpecCheck;
use rpmcrab_core::color::Color;
use rpmcrab_core::config::Config;
use rpmcrab_core::filter::Filter;
use rpmcrab_core::level::Level;
use rpmcrab_core::pkg::spec::SpecPkg;

/// A synthetic spec with `deps` dependency tags, `files` file
/// list entries, and `changelog` changelog entries: the shape of
/// a mid-size distro package, scaled by the parameters.
fn fixture_spec(deps: usize, files: usize, changelog: usize) -> String {
    let mut spec = String::from(
        "# Copyright (c) 2026 Example\n\
         Name:           benchprobe\n\
         Version:        1.2.3\n\
         Release:        1%{?dist}\n\
         Summary:        Benchmark fixture package\n\
         License:        MIT\n\
         URL:            https://example.invalid/benchprobe\n\
         Source0:        https://example.invalid/benchprobe-%{version}.tar.gz\n\
         Patch0:         benchprobe-fix.patch\n\
         BuildArch:      noarch\n",
    );
    for i in 0..deps {
        spec.push_str(&format!("BuildRequires:  pkgconfig(libdep{i}) >= 1.{i}\n"));
        spec.push_str(&format!("Requires:       libdep{i} >= 1.{i}\n"));
    }
    spec.push_str(
        "\n%description\n\
         A synthetic package used only as a benchmark fixture.\n\
         It carries no payload and is never built.\n\
         \n%prep\n\
         %autosetup -p1\n\
         \n%build\n\
         %make_build\n\
         \n%install\n\
         %make_install\n\
         \n%check\n\
         %make_build check\n\
         \n%files\n\
         %license LICENSE\n\
         %doc README.md\n",
    );
    for i in 0..files {
        spec.push_str(&format!("%{{_datadir}}/benchprobe/file{i}.dat\n"));
    }
    spec.push_str("\n%changelog\n");
    for i in 0..changelog {
        spec.push_str(&format!(
            "* Mon Jan {:02} 2026 Bench Probe <bench@example.invalid> - 1.2.3-{}\n\
             - Fixture changelog entry {i}\n\n",
            (i % 28) + 1,
            i + 1
        ));
    }
    spec
}

/// Write the fixture for one size to a temp file that outlives
/// the benchmark group. The directory is leaked on purpose: the
/// benchmark process exits right after, and the OS temp cleaner
/// owns the rest.
fn fixture_path(deps: usize, files: usize, changelog: usize) -> PathBuf {
    let dir = tempfile::tempdir().expect("tempdir for the fixture spec");
    let path = dir.path().join("benchprobe.spec");
    std::fs::write(&path, fixture_spec(deps, files, changelog)).expect("write fixture spec");
    std::mem::forget(dir);
    path
}

fn bench_spec_parse(c: &mut Criterion) {
    let mut group = c.benchmark_group("spec_parse");
    for (label, deps, files, changelog) in [("small", 10, 50, 10), ("large", 200, 2_000, 200)] {
        let path = fixture_path(deps, files, changelog);
        group.bench_with_input(BenchmarkId::from_parameter(label), &path, |b, path| {
            b.iter(|| {
                let pkg = SpecPkg::open(black_box(path)).expect("fixture spec opens");
                black_box(pkg.declared_name_patterns())
            })
        });
    }
    group.finish();
}

fn bench_spec_check(c: &mut Criterion) {
    let config = Config {
        mini_mode: true,
        ..Config::default()
    };
    let mut group = c.benchmark_group("spec_check");
    for (label, deps, files, changelog) in [("small", 10, 50, 10), ("large", 200, 2_000, 200)] {
        let path = fixture_path(deps, files, changelog);
        group.bench_with_input(BenchmarkId::from_parameter(label), &path, |b, path| {
            // Setup is untimed: a fresh check and filter per
            // iteration, as a worker builds them per package, so
            // accumulated check state cannot leak between runs.
            b.iter_batched(
                || {
                    (
                        SpecCheck::new(&config),
                        SpecPkg::open(path).expect("fixture spec opens"),
                        Filter::new(&config, Color::for_tty(false)).expect("filter builds"),
                    )
                },
                |(mut check, pkg, mut filter)| {
                    check.check_spec(&pkg, &config, &mut filter);
                    black_box((
                        filter.printed(Level::Error),
                        filter.printed(Level::Warning),
                        filter.printed(Level::Info),
                    ))
                },
                BatchSize::SmallInput,
            )
        });
    }
    group.finish();
}

/// Marker expressions in the shapes dist-info metadata carries:
/// version floors, platform gates, extras, and compound forms,
/// plus one invalid marker for the fail-closed path.
const MARKERS: &[&str] = &[
    "python_version >= \"3.9\"",
    "python_version < \"4\" and sys_platform == \"linux\"",
    "sys_platform != \"win32\" or os_name == \"posix\"",
    "extra == \"test\"",
    "(python_version >= \"3.10\" and python_version < \"3.13\") or extra == \"dev\"",
    "platform_machine == \"x86_64\" and implementation_name == \"cpython\"",
    "python_version ~= \"3.11\"",
    "python_version >= \"3.9\"; sys_platform == \"linux\"",
];

fn bench_marker_evaluate(c: &mut Criterion) {
    c.bench_function("marker_evaluate", |b| {
        b.iter(|| {
            let mut holds = 0usize;
            for marker in MARKERS {
                if evaluate_marker(black_box(marker), "3.12", "") == Some(true) {
                    holds += 1;
                }
            }
            black_box(holds)
        })
    });
}

criterion_group!(
    benches,
    bench_spec_parse,
    bench_spec_check,
    bench_marker_evaluate
);
criterion_main!(benches);
