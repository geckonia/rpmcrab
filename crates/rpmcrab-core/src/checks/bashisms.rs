//! `BashismsCheck` — bash-specific constructs in `/bin/sh` scripts.
//!
//! Ported from `rpmlint/checks/BashismsCheck.py`. Two findings:
//! `bin-sh-syntax-error` and `potential-bashisms`.
//!
//! The reference shells out to `dash -n` and `checkbashisms`; this port runs
//! `dash -n` when dash exists and skips the file (debug-logged) when it does
//! not, rather than crashing at init like the reference. `checkbashisms` is
//! optional: without it only `potential-bashisms` is suppressed.
//! Files the tools never run on: polyglot wrappers, whose shell prologue
//! hands execution to another interpreter (so the `dash -n` failure is the
//! other language's code), and generator-template files (`.skel`, `.ww`,
//! `.in`), which are rendered before anything executes them.

use std::path::Path;

use crate::check::{Check, add_info};
use crate::checks::shared::{
    dispatch_script_files, has_dispatchable_script, is_posix_shell_script,
};
use crate::config::Config;
use crate::filter::Filter;
use crate::level::Level;
use crate::pkg::Pkg;
use crate::tools::{Tool, ToolSource, test_source};

pub struct BashismsCheck {
    dash: Tool,
    checkbashisms: Tool,
    use_early_fail: bool,
    checked_files: usize,
    /// A checked package held a dispatchable POSIX shell script, so
    /// the tools were actually needed (`check-skipped` gate).
    needed_scripts: bool,
}

impl BashismsCheck {
    pub fn new(_config: &Config) -> Self {
        Self::with_tool_source(ToolSource::Path)
    }

    /// Probe for `dash` and `checkbashisms` under `source`. The reference
    /// crashes when `checkbashisms` is absent; we degrade gracefully instead:
    /// without dash the check is a no-op, without checkbashisms only
    /// `potential-bashisms` is suppressed.
    pub fn with_tool_source(source: ToolSource) -> Self {
        let (dash, _) = Tool::probe(&source, "dash", &["--version"]);
        let (checkbashisms, help) = Tool::probe(&source, "checkbashisms", &["--help"]);
        // The `--early-fail` option speeds the check up; detect it from the
        // probe output instead of spawning twice.
        let use_early_fail = help
            .map(|o| {
                String::from_utf8_lossy(&o.stdout).into_owned()
                    + &String::from_utf8_lossy(&o.stderr)
            })
            .map(|text| text.contains("[-e]"))
            .unwrap_or(false);
        Self {
            dash,
            checkbashisms,
            use_early_fail,
            checked_files: 0,
            needed_scripts: false,
        }
    }

    /// Test entry point: `None` probes the live `PATH`, `Some(dir)`
    /// resolves both tools under `dir`, so tests can drive the whole check
    /// against fake tools without mutating the process environment.
    pub fn with_tool_dir(bin_dir: Option<&Path>) -> Self {
        Self::with_tool_source(test_source(bin_dir))
    }

    /// `(have_dash, use_early_fail)`, kept for the probe tests.
    pub fn detect_tools(bin_dir: Option<&Path>) -> (bool, bool) {
        let check = Self::with_tool_dir(bin_dir);
        (check.have_dash(), check.use_early_fail)
    }

    /// `bin-sh-syntax-error` needs only `dash -n`; `checkbashisms` is optional.
    fn have_dash(&self) -> bool {
        self.dash.is_present()
    }

    /// The findings for one script file, with their levels:
    /// `bin-sh-syntax-error` and/or `potential-bashisms`.
    ///
    /// Pure classification of the two tools' exit codes, split out so tests
    /// can drive it without subprocesses.
    fn classify_bashisms(
        dash_code: Option<i32>,
        bashisms_code: Option<i32>,
    ) -> Vec<(Level, &'static str)> {
        let mut out = Vec::new();
        match dash_code {
            Some(2) => out.push((Level::Warning, "bin-sh-syntax-error")),
            // 127 or spawn failure: dash itself is missing, nothing to report.
            Some(127) | None => return out,
            _ => {}
        }
        if bashisms_code == Some(1) {
            // Deliberate divergence (#593): info, not a warning.
            out.push((Level::Info, "potential-bashisms"));
        }
        out
    }

    /// Run the tools and classify their exit codes.
    fn check_bashisms(&self, path: &str) -> Vec<(Level, &'static str)> {
        let dash_code = self.run_dash(path);
        let bashisms_code = self.run_checkbashisms(path);
        Self::classify_bashisms(dash_code, bashisms_code)
    }

    fn run_dash(&self, path: &str) -> Option<i32> {
        let mut cmd = self.dash.command()?;
        cmd.args(["-n", path]).env("LC_ALL", "C");
        cmd.output().ok()?.status.code()
    }

    fn run_checkbashisms(&self, path: &str) -> Option<i32> {
        let mut cmd = self.checkbashisms.command()?;
        cmd.arg(path).env("LC_ALL", "C");
        if self.use_early_fail {
            cmd.arg("-e");
        }
        cmd.output().ok()?.status.code()
    }
}

impl Check for BashismsCheck {
    fn name(&self) -> &'static str {
        "BashismsCheck"
    }

    fn skipped(&self) -> Vec<String> {
        if !self.needed_scripts {
            return Vec::new();
        }
        let mut out = Vec::new();
        if !self.dash.is_present() {
            out.push(
                "dash not found: bin-sh-syntax-error and potential-bashisms not checked"
                    .to_string(),
            );
        } else if !self.checkbashisms.is_present() {
            out.push("checkbashisms not found: potential-bashisms not checked".to_string());
        }
        out
    }

    /// This check never emits errors (its findings are warnings and
    /// info), so `--errors-only` skips it.
    fn max_severity(&self) -> Level {
        Level::Warning
    }

    fn check_binary(&mut self, pkg: &Pkg, _config: &Config, out: &mut Filter) {
        if !self.needed_scripts && has_dispatchable_script(pkg, is_posix_shell_script) {
            self.needed_scripts = true;
        }
        if !self.have_dash() {
            log::debug!("BashismsCheck: dash not found, skipping");
            return;
        }
        // Cache by md5 like the reference (kernel-source ships the same
        // script in several packages).
        let mut cache: std::collections::HashMap<String, Vec<(Level, &'static str)>> =
            std::collections::HashMap::new();
        self.checked_files += dispatch_script_files(
            pkg,
            is_posix_shell_script,
            &mut cache,
            |path| self.check_bashisms(path),
            |pkg, pkgfile, warnings, out| {
                for (level, warning) in warnings.clone() {
                    add_info(out, level, pkg, warning, &[&pkgfile.name]);
                }
            },
            out,
        );
    }

    fn reset(&mut self) {
        self.checked_files = 0;
    }

    fn checked_files(&self) -> Option<usize> {
        Some(self.checked_files)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn e3_checked_files_reports_actual_count() {
        use crate::check::Check;
        let mut check = BashismsCheck::new(&Config::default());
        check.checked_files = 7;
        assert_eq!(check.checked_files(), Some(7));
    }

    use crate::color::Color;
    use crate::pkg::pkgfile::PkgFile;

    #[cfg(unix)]
    fn fake_tool(dir: &std::path::Path, name: &str, body: &str) {
        use std::os::unix::fs::PermissionsExt;
        let path = dir.join(name);
        std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).expect("write fake tool");
        let mut perms = std::fs::metadata(&path)
            .expect("stat fake tool")
            .permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&path, perms).expect("chmod fake tool");
        // A just-written script can still be "text file busy" (ETXTBSY) on
        // first spawn under parallel load; settle it so probes below see an
        // exec-ready tool.
        for _ in 0..100 {
            match std::process::Command::new(&path).arg("--version").output() {
                Ok(_) => return,
                Err(e) if e.raw_os_error() == Some(26) => {
                    std::thread::sleep(std::time::Duration::from_millis(1));
                }
                Err(e) => panic!("fake tool {} failed: {e}", path.display()),
            }
        }
        panic!("fake tool {} stayed busy", path.display());
    }

    #[test]
    #[cfg(unix)]
    fn detect_tools_finds_probed_tools() {
        let dir = tempfile::tempdir().expect("tmpdir");
        fake_tool(dir.path(), "dash", "echo 'dash 0.5.12'");
        fake_tool(
            dir.path(),
            "checkbashisms",
            "echo 'usage: checkbashisms [-e] file'",
        );
        assert_eq!(BashismsCheck::detect_tools(Some(dir.path())), (true, true));
    }

    #[test]
    #[cfg(unix)]
    fn detect_tools_reports_missing_checkbashisms() {
        let dir = tempfile::tempdir().expect("tmpdir");
        fake_tool(dir.path(), "dash", "echo 'dash 0.5.12'");
        // dash alone suffices for bin-sh-syntax-error; only the
        // checkbashisms-dependent early-fail probe is negative.
        assert_eq!(BashismsCheck::detect_tools(Some(dir.path())), (true, false));
    }

    #[test]
    #[cfg(unix)]
    fn detect_tools_reports_missing_dash() {
        let dir = tempfile::tempdir().expect("tmpdir");
        fake_tool(
            dir.path(),
            "checkbashisms",
            "echo 'usage: checkbashisms [-e] file'",
        );
        assert_eq!(BashismsCheck::detect_tools(Some(dir.path())), (false, true));
    }

    #[test]
    #[cfg(unix)]
    fn skipped_names_the_absent_tools() {
        let dir = tempfile::tempdir().expect("tmpdir");
        // No checked input needed the tools yet: absence alone is
        // not a skipped check.
        let mut check = BashismsCheck::with_tool_dir(Some(dir.path()));
        assert!(check.skipped().is_empty());
        check.needed_scripts = true;
        assert_eq!(
            check.skipped(),
            vec![
                "dash not found: bin-sh-syntax-error and potential-bashisms not checked"
                    .to_string()
            ]
        );
        fake_tool(dir.path(), "dash", "echo 'dash 0.5.12'");
        let mut check = BashismsCheck::with_tool_dir(Some(dir.path()));
        check.needed_scripts = true;
        assert_eq!(
            check.skipped(),
            vec!["checkbashisms not found: potential-bashisms not checked".to_string()]
        );
        fake_tool(
            dir.path(),
            "checkbashisms",
            "echo 'usage: checkbashisms [-e] file'",
        );
        let mut check = BashismsCheck::with_tool_dir(Some(dir.path()));
        check.needed_scripts = true;
        assert!(check.skipped().is_empty());
    }

    #[test]
    #[cfg(unix)]
    fn detect_tools_detects_early_fail_support() {
        let dir = tempfile::tempdir().expect("tmpdir");
        fake_tool(dir.path(), "dash", "echo 'dash 0.5.12'");
        fake_tool(
            dir.path(),
            "checkbashisms",
            "echo 'usage: checkbashisms file'",
        );
        assert_eq!(BashismsCheck::detect_tools(Some(dir.path())), (true, false));
    }

    #[test]
    fn syntax_error_is_reported() {
        assert_eq!(
            BashismsCheck::classify_bashisms(Some(2), Some(0)),
            vec![(Level::Warning, "bin-sh-syntax-error")]
        );
    }

    #[test]
    fn syntax_error_and_bashisms_combine() {
        assert_eq!(
            BashismsCheck::classify_bashisms(Some(2), Some(1)),
            vec![
                (Level::Warning, "bin-sh-syntax-error"),
                (Level::Info, "potential-bashisms")
            ]
        );
    }

    #[test]
    fn clean_dash_with_bashisms() {
        assert_eq!(
            BashismsCheck::classify_bashisms(Some(0), Some(1)),
            vec![(Level::Info, "potential-bashisms")]
        );
    }

    #[test]
    fn clean_run_is_quiet() {
        assert!(BashismsCheck::classify_bashisms(Some(0), Some(0)).is_empty());
    }

    #[test]
    fn missing_dash_reports_nothing() {
        // dash exit 127 (or a spawn failure): the tool is absent, and the
        // reference's FileNotFoundError path yields no findings either.
        assert!(BashismsCheck::classify_bashisms(Some(127), Some(1)).is_empty());
        assert!(BashismsCheck::classify_bashisms(None, Some(1)).is_empty());
    }

    #[test]
    fn dash_syntax_error_without_checkbashisms() {
        // checkbashisms absent (None exit code): bin-sh-syntax-error still
        // fires from `dash -n` alone.
        assert_eq!(
            BashismsCheck::classify_bashisms(Some(2), None),
            vec![(Level::Warning, "bin-sh-syntax-error")]
        );
    }

    #[test]
    fn clean_dash_without_checkbashisms() {
        assert!(BashismsCheck::classify_bashisms(Some(0), None).is_empty());
    }

    /// Dash-only emission: a fake `dash` exiting 2 with no `checkbashisms`
    /// in the tool dir emits exactly one `bin-sh-syntax-error` finding
    /// (W, naming the script) and no `potential-bashisms`.
    #[test]
    #[cfg(unix)]
    fn dash_only_emits_syntax_error() {
        let tools = tempfile::tempdir().expect("tmpdir");
        fake_tool(tools.path(), "dash", "exit 2");
        let scripts = tempfile::tempdir().expect("tmpdir");
        let script = scripts.path().join("bad.sh");
        std::fs::write(&script, "#!/bin/sh\nif then\n").expect("write script");
        let mut pkg = Pkg::open(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm"),
            &std::env::temp_dir(),
            true,
        )
        .expect("open fixture pkg");
        pkg.name = "bashisms-test".to_string();
        pkg.files.clear();
        pkg.files.push(PkgFile {
            name: "/usr/bin/bad.sh".to_string(),
            path: script.to_string_lossy().into_owned(),
            mode: 0o100755,
            magic: "POSIX shell script".to_string(),
            ..Default::default()
        });
        let config = Config::default();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let mut check = BashismsCheck::with_tool_dir(Some(tools.path()));
        check.check_binary(&pkg, &config, &mut out);
        let results = out.results().to_vec();
        assert_eq!(results.len(), 1, "one finding expected: {results:?}");
        let (name, line) = &results[0];
        assert_eq!(name, "bin-sh-syntax-error");
        assert!(line.contains("/usr/bin/bad.sh"), "detail lost: {line}");
        assert_eq!(out.result_levels(), &[Level::Warning]);
        assert!(
            results.iter().all(|(n, _)| n != "potential-bashisms"),
            "checkbashisms absent, yet potential-bashisms fired: {results:?}"
        );
    }

    /// A wrapper file emits nothing even when the fake `dash` exits 2.
    #[test]
    #[cfg(unix)]
    fn dash_only_skips_wrapper() {
        let tools = tempfile::tempdir().expect("tmpdir");
        fake_tool(tools.path(), "dash", "exit 2");
        let scripts = tempfile::tempdir().expect("tmpdir");
        let script = scripts.path().join("gui");
        std::fs::write(
            &script,
            "#!/bin/sh\nexec wish \"$0\" -- \"$@\"\nset appvers {1.0}\n",
        )
        .expect("write script");
        let mut pkg = Pkg::open(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm"),
            &std::env::temp_dir(),
            true,
        )
        .expect("open fixture pkg");
        pkg.name = "bashisms-test".to_string();
        pkg.files.clear();
        pkg.files.push(PkgFile {
            name: "/usr/bin/gui".to_string(),
            path: script.to_string_lossy().into_owned(),
            mode: 0o100755,
            magic: "POSIX shell script".to_string(),
            ..Default::default()
        });
        let config = Config::default();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let mut check = BashismsCheck::with_tool_dir(Some(tools.path()));
        check.check_binary(&pkg, &config, &mut out);
        assert!(out.results().is_empty(), "wrapper must stay silent");
    }

    /// A wrapper file with a non-UTF-8 byte elsewhere in it still emits
    /// nothing: the content read is lossy, so one bad byte cannot disable
    /// the wrapper scan the way a strict UTF-8 read would.
    #[test]
    #[cfg(unix)]
    fn dash_only_skips_non_utf8_wrapper() {
        let tools = tempfile::tempdir().expect("tmpdir");
        fake_tool(tools.path(), "dash", "exit 2");
        let scripts = tempfile::tempdir().expect("tmpdir");
        let script = scripts.path().join("gui");
        std::fs::write(
            &script,
            b"#!/bin/sh\nexec wish \"$0\" -- \"$@\"\n# \xff\nset x {1}\n",
        )
        .expect("write script");
        let mut pkg = Pkg::open(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm"),
            &std::env::temp_dir(),
            true,
        )
        .expect("open fixture pkg");
        pkg.name = "bashisms-test".to_string();
        pkg.files.clear();
        pkg.files.push(PkgFile {
            name: "/usr/bin/gui".to_string(),
            path: script.to_string_lossy().into_owned(),
            mode: 0o100755,
            magic: "POSIX shell script".to_string(),
            ..Default::default()
        });
        let config = Config::default();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let mut check = BashismsCheck::with_tool_dir(Some(tools.path()));
        check.check_binary(&pkg, &config, &mut out);
        assert!(out.results().is_empty(), "wrapper must stay silent");
    }

    /// A template file emits nothing even when the fake `dash` exits 2.
    #[test]
    #[cfg(unix)]
    fn dash_only_skips_template() {
        let tools = tempfile::tempdir().expect("tmpdir");
        fake_tool(tools.path(), "dash", "exit 2");
        let scripts = tempfile::tempdir().expect("tmpdir");
        let script = scripts.path().join("meas.sh.skel");
        std::fs::write(&script, "#!/bin/sh\nERL_HOME=<path to otp top dir>\n")
            .expect("write script");
        let mut pkg = Pkg::open(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../tests/parity/pkg/inputs/fcprobe-1-1.noarch.rpm"),
            &std::env::temp_dir(),
            true,
        )
        .expect("open fixture pkg");
        pkg.name = "bashisms-test".to_string();
        pkg.files.clear();
        pkg.files.push(PkgFile {
            name: "/usr/share/doc/x/meas.sh.skel".to_string(),
            path: script.to_string_lossy().into_owned(),
            mode: 0o100644,
            magic: "POSIX shell script".to_string(),
            ..Default::default()
        });
        let config = Config::default();
        let mut out = Filter::new(&config, Color::for_tty(false)).unwrap();
        let mut check = BashismsCheck::with_tool_dir(Some(tools.path()));
        check.check_binary(&pkg, &config, &mut out);
        assert!(out.results().is_empty(), "template must stay silent");
    }

    #[test]
    fn reset_zeroes_checked_files() {
        let config = Config::default();
        let mut check = BashismsCheck::new(&config);
        check.checked_files = 5;
        check.reset();
        assert_eq!(check.checked_files(), Some(0));
    }
}
