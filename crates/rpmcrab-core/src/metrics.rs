//! Observability counters for a lint run: how many checks ran or
//! were skipped, how many inputs parsed or failed to open, and how
//! many findings each severity retained.
//!
//! One [`Metrics`] belongs to a run. It is interior-mutable through
//! atomic counters, so worker threads record through a shared
//! `Arc<Metrics>` without locking, and readers take a
//! [`MetricsSnapshot`] — the same store-and-snapshot shape as the
//! stage timings in freshcrab's `metrics` module, with counter
//! names in the same snake_case form. The store is in-memory only:
//! a new run starts from zero. The JSON report's
//! `summary.metrics` object is the snapshot's machine-readable
//! form ([`MetricsSnapshot::json_value`]).
//!
//! Findings are the one counter family this store does not record
//! itself: the [`Filter`](crate::filter::Filter) already counts
//! retained findings by final level and suppressed findings at
//! emit time, and it is the authoritative source (it also sees
//! the run-level findings `after_checks` and the rpmlintrc audits
//! emit on the main thread).
//! [`Lint::metrics_snapshot`](crate::lint::Lint::metrics_snapshot) fills the
//! snapshot's findings fields from the filter; a bare
//! [`Metrics::snapshot`] leaves them zero.

use std::sync::atomic::{AtomicU64, Ordering};

/// Add `n` to `counter`, saturating at `u64::MAX`: a wrapped
/// counter would read as a small count for a huge run.
fn bump(counter: &AtomicU64, n: u64) {
    let mut current = counter.load(Ordering::Relaxed);
    loop {
        let next = current.saturating_add(n);
        if next == current {
            return;
        }
        match counter.compare_exchange_weak(current, next, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => return,
            Err(actual) => current = actual,
        }
    }
}

/// The run's observability counters, shared between the main
/// thread and the worker threads through an `Arc`.
#[derive(Debug, Default)]
pub struct Metrics {
    checks_run: AtomicU64,
    checks_skipped: AtomicU64,
    packages_parsed: AtomicU64,
    specfiles_parsed: AtomicU64,
    parse_failures: AtomicU64,
}

impl Metrics {
    /// An empty store: every counter at zero.
    pub fn new() -> Self {
        Self::default()
    }

    /// Record one check dispatch: a loaded check called for one
    /// package or spec input, or an `after_checks` call.
    pub(crate) fn record_check_run(&self) {
        bump(&self.checks_run, 1);
    }

    /// Record `n` configured checks that were not loaded for the
    /// run (see [`MetricsSnapshot::checks_skipped`]).
    pub(crate) fn record_checks_skipped(&self, n: u64) {
        bump(&self.checks_skipped, n);
    }

    /// Record one RPM input (file or installed package) opened
    /// successfully.
    pub(crate) fn record_package_parsed(&self) {
        bump(&self.packages_parsed, 1);
    }

    /// Record one `.spec` input opened successfully.
    pub(crate) fn record_specfile_parsed(&self) {
        bump(&self.specfiles_parsed, 1);
    }

    /// Record one input that failed to open and became a fatal
    /// per-package result.
    pub(crate) fn record_parse_failure(&self) {
        bump(&self.parse_failures, 1);
    }

    /// The counters as a snapshot. The findings fields are zero
    /// here; [`Lint::metrics_snapshot`] fills them from the
    /// filter, the authoritative findings counter.
    ///
    /// [`Lint::metrics_snapshot`]: crate::lint::Lint::metrics_snapshot
    pub fn snapshot(&self) -> MetricsSnapshot {
        MetricsSnapshot {
            checks_run: self.checks_run.load(Ordering::Relaxed),
            checks_skipped: self.checks_skipped.load(Ordering::Relaxed),
            packages_parsed: self.packages_parsed.load(Ordering::Relaxed),
            specfiles_parsed: self.specfiles_parsed.load(Ordering::Relaxed),
            parse_failures: self.parse_failures.load(Ordering::Relaxed),
            findings_error: 0,
            findings_warning: 0,
            findings_info: 0,
            findings_filtered: 0,
        }
    }
}

/// The whole store, as read through [`Metrics::snapshot`] or
/// [`Lint::metrics_snapshot`](crate::lint::Lint::metrics_snapshot).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct MetricsSnapshot {
    /// Check dispatches: one per loaded check per package or
    /// spec input, plus one per check for each `after_checks`
    /// pass. An input that failed to open dispatched no check.
    pub checks_run: u64,
    /// Configured check names not loaded for the run — not
    /// implemented, dropped by `--errors-only`, or narrowed out
    /// by `--checks` — counted once per unique name when the run
    /// is built, however many packages it then checks.
    pub checks_skipped: u64,
    /// RPM inputs (files and installed packages) opened
    /// successfully.
    pub packages_parsed: u64,
    /// `.spec` inputs opened successfully.
    pub specfiles_parsed: u64,
    /// Inputs that failed to open and became fatal per-package
    /// results. A package that opened and then failed while
    /// being checked is not a parse failure.
    pub parse_failures: u64,
    /// Retained findings at Error, by final level (after scoring
    /// promotion, strict promotion, severity overrides and the
    /// build-env cap; suppressed findings excluded).
    pub findings_error: u64,
    /// Retained findings at Warning, by final level.
    pub findings_warning: u64,
    /// Retained findings at Info, by final level.
    pub findings_info: u64,
    /// Findings suppressed by a filter at emit time.
    pub findings_filtered: u64,
}

impl MetricsSnapshot {
    /// The machine-readable form for the JSON report's
    /// `summary.metrics` object: one snake_case counter per
    /// field, in field order.
    pub fn json_value(&self) -> serde_json::Value {
        serde_json::json!({
            "checks_run": self.checks_run,
            "checks_skipped": self.checks_skipped,
            "packages_parsed": self.packages_parsed,
            "specfiles_parsed": self.specfiles_parsed,
            "parse_failures": self.parse_failures,
            "findings_error": self.findings_error,
            "findings_warning": self.findings_warning,
            "findings_info": self.findings_info,
            "findings_filtered": self.findings_filtered,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counters_accumulate_into_the_snapshot() {
        let metrics = Metrics::new();
        metrics.record_check_run();
        metrics.record_check_run();
        metrics.record_checks_skipped(3);
        metrics.record_package_parsed();
        metrics.record_specfile_parsed();
        metrics.record_specfile_parsed();
        metrics.record_parse_failure();
        assert_eq!(
            metrics.snapshot(),
            MetricsSnapshot {
                checks_run: 2,
                checks_skipped: 3,
                packages_parsed: 1,
                specfiles_parsed: 2,
                parse_failures: 1,
                // Findings live in the filter; a bare snapshot
                // leaves them zero for Lint to fill.
                findings_error: 0,
                findings_warning: 0,
                findings_info: 0,
                findings_filtered: 0,
            }
        );
    }

    #[test]
    fn counters_saturate_instead_of_wrapping() {
        let metrics = Metrics::new();
        metrics.checks_run.store(u64::MAX, Ordering::Relaxed);
        metrics.record_check_run();
        metrics.record_checks_skipped(u64::MAX);
        metrics.record_checks_skipped(1);
        let snapshot = metrics.snapshot();
        assert_eq!(snapshot.checks_run, u64::MAX);
        assert_eq!(snapshot.checks_skipped, u64::MAX);
    }

    #[test]
    fn json_value_carries_every_counter() {
        let snapshot = MetricsSnapshot {
            checks_run: 10,
            checks_skipped: 2,
            packages_parsed: 3,
            specfiles_parsed: 1,
            parse_failures: 1,
            findings_error: 4,
            findings_warning: 5,
            findings_info: 6,
            findings_filtered: 7,
        };
        assert_eq!(
            snapshot.json_value(),
            serde_json::json!({
                "checks_run": 10,
                "checks_skipped": 2,
                "packages_parsed": 3,
                "specfiles_parsed": 1,
                "parse_failures": 1,
                "findings_error": 4,
                "findings_warning": 5,
                "findings_info": 6,
                "findings_filtered": 7,
            })
        );
    }
}
