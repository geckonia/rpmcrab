# rpmcrab design — the compatibility contract

This document is the specification for rpmcrab; the roadmap lives in the
milestones and issues, never here. When a decision changes, edit this file
in the same change and say why.

The reference implementation is `rpmlint` **2.10.0** (openSUSE flavour,
`checks: 43`), CPython, GPL-2.0-or-later, at
`rpm-software-management/rpmlint`. rpmcrab is a drop-in replacement rewritten
in Rust. This file defines, precisely, what "drop-in" means — and where
divergence is intentional.

---

## 1. Purpose and scope

rpmcrab matches rpmlint's command line, TOML configuration, `rpmlintrc`
filters, and the frozen output and exit-code contract that external tooling
consumes. It is **not** a bug-for-bug port: upstream false positives and
never-firing checks are fixed, and every fix is recorded in a
machine-enforced ledger (`tests/parity/divergences.toml`). Behavioural
divergence is permitted whenever it makes sense, with every departure
recorded in the ledger; the output wire format is permanent.

The governing principle: **freeze the output, diverge the findings.** The
bytes that leave the process are a contract; the set of findings a check
produces is not.

---

## 2. Non-goals

- **Not a general RPM build tool.** rpmcrab lints; it does not build, sign or
  install packages.
- **Not a dynamic check plugin host.** rpmlint can `importlib` an arbitrary
  Python module named in `Checks`. rpmcrab cannot load third-party check code
  at runtime; see §7.3. This is a deliberate, recorded departure.
- **Not a library for embedding**. `rpmcrab-core` is a crate so the
  binary and the tests can share it, not a public API commitment.
- **Not bit-identical to upstream bugs.** Where rpmlint is wrong, rpmcrab is
  right, with a ledger entry.
- **Not a port of the `rpmdiff` companion binary.** `rpmdiff` diffs two RPM
  files' metadata for humans; it is a separate binary outside the lint
  pipeline, and nothing in openSUSE automation consumes it — OBS build
  comparison runs `build-compare`'s `pkg-diff.sh`, which does deeper,
  build-noise-normalized content comparison and is intentionally
  dependency-free. Porting `rpmdiff` would serve no consumer.

---

## 3. Decision log

| # | Decision | Choice | Reason |
|---|----------|--------|--------|
| 1 | Crate name | `rpmcrab` | Free on crates.io; no Rust rpmlint exists. |
| 2 | Repository | `geckonia/rpmcrab` | Org repo. |
| 3 | RPM backend | `librpm` FFI | See §3.1. |
| 4 | Parity rule | Freeze output, diverge findings | External consumers grep the output. |
| 5 | Licence | GPL-2.0-or-later | Matches rpmlint; config/description data carries over unambiguously. |
| 6 | Package source | Sum type (`PkgSource`), not flag fields | §7.5 — illegal source states unrepresentable. |
| 7 | Named durations | One insertion-ordered type | §7.5 — `Pkg.timers` and the lint accumulator share it. |
| 8 | Check execution | Parallel by package (`-j`), deterministic reassembly | §8 — the unit of parallelism is the package; findings reassemble into the frozen order. |
| 9 | Precision measurement | Distro-scale set; procedure recorded with the measurement | §5.1 — hand cases pin the surface, they cannot measure FP rates. |

### 3.1 RPM backend

**Chosen: `librpm` FFI** — the `rpm-software-management/librpm.rs` binding,
`librpm` 0.6.0, MPL-2.0. It exposes the whole RPM-reading surface a linter
needs: the header (`package::PackageHeader`), the file list (`files::Files`,
wrapping `rpmfiles`), the rpmdb (`db::Db::{find, find_glob, find_regex}`), EVR
comparison (`version::{vercmp, Version}`), and dependency info
(`dep::{Dependencies, DepFlags}`). Wrapping librpm 1:1 mirrors rpmlint, which is
itself a thin wrapper over librpm via rpm-python.

**Costs, all accepted.** `librpm-sys` generates bindings with bindgen, so the
build requires the RPM development headers (`rpm-devel` / `librpm-dev`) on the
default search paths of every host and CI runner; a non-default prefix needs
the paths exported first (see `scripts/dev-env.sh`). The binary links
`librpm`/`librpmio` at runtime (present on any RPM distro); and on macOS the
Homebrew `rpm` formula provides librpm, so the `rust-macos` CI leg builds and
tests natively there.
`unsafe_code = "forbid"` still holds in `rpmcrab-core`: only the safe
binding API is used, and `unsafe` stays inside the `librpm`/`librpm-sys`
crates.

**Rejected: pure Rust (`rpm` + `rpm-version`).** The `rpm` crate parses the
format layer but declares the rpmdb a non-goal and implements no RPM
dependency/rich-dependency semantics, so it would have forced a second, weaker
RPM model plus `rpm -q`/`rpm2archive` subprocesses for the rest.

**Extraction.** `librpm`'s safe `archive::PackageReader` returns zero entries
for the compressed payloads that are all real-world RPMs — it omits the
`Fdopen(fdi, "r.<compressor>")` step `rpm2archive` performs. Payload extraction
is therefore native (`pkg/extract.rs`): the container is parsed with the
pure-Rust `rpm` crate, the payload decompressed in-stream (gzip/xz/zstd), and
the newc cpio entries materialized directly — reproducing `rpm2archive | tar
-xz` plus the reference's `chmod -R +rX .`, including setuid preservation.

**Escape hatch.** If the binding proves too incomplete, the header/file layers
can move to the `rpm` crate behind a feature; not in the default build.

### 3.2 The reference is the openSUSE flavour, not upstream

The contract target is **openSUSE rpmlint 2.10.0** — the `opensuse` branch of
`rpm-software-management/rpmlint`, which is what openSUSE builds and
`rpmlint-mini` ship. It is **not** upstream `main`. The openSUSE branch carries
behavioural patches on top of upstream; where it diverges, the **openSUSE
behaviour is the contract**. The reference is **pinned** to commit `84848c0` by
`scripts/setup-rpmlint-ref.sh`, and every captured case records that SHA in
`meta.toml` (`reference_sha`) — a floating clone is not a frozen reference.

Catalogued from the full `main..opensuse` diff, including the patches *inside*
existing checks:

**Process / plumbing patches** (`cli.py`, `config.py`, `lint.py`, `pkg.py`,
`filter.py`):

- **Forced `--permissive`** unless `-s/--strict` (`cli.py`) — rpmcrab has
  no `PermissiveByDefault` config key and no forced-permissive default;
  see §4.6.
- **rpmlintrc auto-loading rewrite** (`lint.py`) — the OBS `SOURCES` dirs
  come from the `RpmlintrcSearchPaths` config key; multiple files, different
  messages — see §4.8.
- **`--mini-mode` / `-m` flag + `mini_mode` config** (`cli.py`, `config.py`) —
  the `rpmlint-mini` wrapper contract. See §4.10.
- **Skip-rpmlint-on-rpmlint guard** (`lint.py`) — the
  `SkipPackagePatterns` config key (default
  `/home/abuild/rpmbuild/RPMS/noarch/rpmlint-\d`): any positional matching
  prints `Skipping rpmlint for rpmlint package!` and exits 0.
- **Description `#VAR#` templating** (`filter.py`,
  `_replace_description_variables`): `#WORD#` tokens in error descriptions are
  recursively expanded. A `#VAR#` with no matching description key raises
  `KeyError`, and a circular reference raises `ValueError` — both **crash the
  linter**, and rpmcrab reproduces the crash (no divergence entry).
- **Extraction stderr always suppressed** (`pkg.py`) — the
  `SuppressExtractionStderr` config key (default `true`), kept for config
  compatibility but a no-op: native extraction spawns no child whose stderr
  could leak, even in verbose mode.

**Check-internal patches** (these change *findings*, so each wants a corpus
case or an explicit ledger entry):

- `AlternativesCheck`: new `W: update-alternatives-use` from a package registering an alternative with update-alternatives (convert to libalternatives; the structural registration findings stay `E`).
- `BinariesCheck`: `missing-call-to-setgroups-before-setuid` severity
  is a uniform `W` in rpmcrab (fix-and-diverge #743); upstream splits
  (`E if is_uid else W`). Not a flavour patch.
- `BinariesCheck`: `binary-in-etc` also fires under `/usr/etc/`.
- `DBusPolicyCheck`: new `E: dbus-policy-allow-wildcard` (bsc#1220215) and
  `W: dbus-policy-allow-receive`.
- `PAMModulesCheck`: ghost files emit `E: pam-ghost-module` instead of
  being skipped.
- `SpecCheck`: new `E: obsolete-suse-version-check` / `E:
  invalid-suse-version-check` from `%suse_version` comparisons, and new
  `W: sle-version-check` from `%sle_version` / `%sles_version` comparisons,
  and new `W: update-desktop-files-in-requires-post` from
  `update-desktop-files` in `Requires(post)`, and new
  `W: python-pytest-without-pytest-arch` from plain `%pytest` in the
  `%check` section of an archful Python package,
  and new `W: dead-configure-flag` from known-dead `%configure` flags,
  and new `W: obsolete-scriptlet-macro` from obsolete desktop/mime/icon-cache
  scriptlet macros, and new `W: suse-version-gt-guard` from bare `>`
  guards on the current `%suse_version` series (1600-1699) and on
  `%sle_version` / `%sles_version` (the SLE 15 `> 1500` split stays
  quiet while SLE 15 is supported), and new
  `W: parse-time-construct-in-tag` from parse-time constructs in preamble
  tag values and `%include` directives, and new `E: buildroot-write-in-check`
  from buildroot mutations in `%check`, and new `W:
  rust-tier1-arches-empty-fallback` from empty/undefined fallbacks around
  `%{rust_tier1_arches}`, and new `W:
  redundant-gcc-cxx-with-kf6-extra-cmake-modules` from a `gcc-c++`
  BuildRequires made redundant by `kf6-extra-cmake-modules`, and new
  `W: no-%check-section-with-tests` from a missing %check section when
  the sources ship test files, and new SUSE-flavor `E:
  hardcoded-vendor-tag` / `E: hardcoded-distribution-tag` from a literal
  preamble `Vendor:` / `Distribution:` value, with
  `hardcoded-packager-tag` recalibrated from `W:` to `E:` under the SUSE
  flavors (the generic flavor preserves the pre-existing behaviour): the
  build system sets that identity for the target product.
- `TagsCheck`: the `obs` scheme is accepted by `invalid-url`, and
  new `W: exact-version-pin` from exact-version Requires:/BuildRequires:
  pins, and new `W: obsoletes-conflicts-same-name` from a name in both
  Obsoletes: and Conflicts:, and new `W: isa-qualified-dependency`
  from ISA-qualified Requires:/Supplements: entries.
- `SourceCheck`: new `W: source-fetchcontent-network-fetch` from
  `FetchContent` calls in CMake files inside source archives, and new
  `W: source-meson-wrap-network-fetch` from `[wrap-git]` / `[wrap-file]`
  URL fetches in meson wrap files, and `# Source-Binary-Exception:`
  lines in the spec silence the prebuilt-binary findings they name.
- `FilesCheck`: `/var/spool/mail` dropped from `STANDARD_DIRS`, and new
  `W: static-library-in-main-or-devel-package` from `.a` files in main or
  `-devel` packages (replacing the reference's `W:
  devel-file-in-non-devel-package` for archives, except a `.a` listed as
  documentation, which stays quiet), and new `W:
  private-js-in-nodejs-sitelib` from JavaScript files under
  `%{nodejs_sitelib}` that are not the package's own module.
- `LogrotateCheck`: `/usr/etc/logrotate.d/` is also accepted.

**The extra checks** (see §7.3, §8): the flavour enables **11 openSUSE-only
check modules** (`BrandingPolicyCheck`, `DeviceFilesCheck`, `FileDigestCheck`,
`FilelistCheck`, `KMPPolicyCheck`, `PolkitCheck`, `SUIDPermissionsCheck`,
`SystemdInstallCheck`, `SystemdTmpfilesCheck`, `WorldWritableCheck`,
`AtomicUpdateCheck`) **plus 4 checks it switches on**
(`BashismsCheck`, `TmpFilesCheck`, `SysVInitOnSystemdCheck`,
`SharedLibraryPolicyCheck`). Note `FileMetadataCheck.py` exists in the tree but
is **not** in `opensuse.toml`'s `Checks` — it is dormant and runs nothing; do
not port it.

Python-version compat shims (`tomllib`→`tomli`, `importlib.metadata`
fallbacks) have no behavioural impact for a Rust port.

---

## 4. The frozen surface

These are **byte-identical to openSUSE rpmlint 2.10.0 and permanent.** Changing
any of them is a breaking change. The `parity` CI job enforces them against the
corpus (§6).

### 4.1 The finding line

```
{filename}{arch}:{line} {L}: {check}{details}\n
```

- `filename` = `Path(package.name).name` (the `Name:` tag for binaries, the
  spec filename for `.spec`).
- `arch` = `.{arch}` where arch ∈ {real arch, `src`, `nosrc`, absent}.
- `line` = `{n}:` only for spec linting; omitted for binary findings.
- `L` ∈ {`E`, `W`, `I`}.
- `check` is space-free (rpmlint raises otherwise).
- `details` = each non-empty detail prefixed with a single space, concatenated.

There is no badness column and no badness value. The reference renders
` (Badness: {n})` after the check name (only when n > 1); the difference
is ledgered in `tests/parity/divergences.toml`.

Examples that must reproduce exactly:

```
llvm21.src: W: unused-rpmlintrc-filter "devel-file-in-non-devel-package .*/usr/include/.*"
qdmr.spec:24: W: libdir-macro-in-noarch-package (main package) %{_libdir}/foo
llvm21-gold.aarch64: E: suse-zypp-packageand packageand(clang21:binutils)
```

### 4.2 The filter-match string

`Filters` regexes run against the **de-coloured** line, in the same layout as
the printed line (which likewise carries no badness column) and
without any description:

```
{filename}{arch}:{line} {L}: {check}{details}
```

Matching is **unanchored `re.search`** over that whole string. This is the
de-facto wire format; every `addFilter` in the wild targets it.

**Regex engine.** rpmlint compiles `Filters` with Python `re`, which supports
lookahead, lookbehind and backreferences. The Rust `regex` crate deliberately
rejects those constructs, so using it would silently change which existing
filters compile and match — a parity break on the frozen surface. rpmcrab
therefore uses **`fancy-regex`** (pure Rust, unsafe-free), which wraps `regex`
for the fast path and falls back to a backtracking engine for the fancy
constructs. The backtracking cost is accepted: filter matching runs once per
finding and is not the hot path, and rpmlint itself does a linear regex sweep
per finding. Catastrophic-backtracking filters are a pre-existing user input,
not a new attack surface.

### 4.3 Suppression is applied at emit time

A finding suppressed by a filter is invisible to the footer **and** the exit
code — it is dropped before the per-level counters are
incremented, not merely hidden from stdout. The three mechanisms, applied in
order at emit time:

1. `BlockedFilters` — exact check-name equality → the finding is *unfilterable*.
2. `FilterErrorTitles` — exact check-name equality → suppressed.
3. `Filters` — unanchored regex over the match string → suppressed, and the
   pattern is recorded as *used* (for the unused-filter audit).

### 4.4 Sort order

Findings sort on the key `(check_name, level_token)` with `reverse=True`
(`filter.py` `__diag_sortkey`), so check names group **reverse-alphabetically**.
The level token is the second whitespace-separated field of the (possibly
coloured) line, which makes the within-check severity order **tty-dependent**:

- **Piped** (no tty — the case build tooling and this corpus exercise): the
  tokens are the bare `W:` / `I:` / `E:`, and descending byte order gives
  **W > I > E**.
- **On a tty**: the tokens carry ANSI colour codes (`\033[33mW:`, `\033[31mE:`,
  `\033[1mI:`), and descending byte order gives **W > E > I**.

The sort is **stable** (Python `list.sort`), so within equal `(check, level)`
keys the package insertion order is preserved.

### 4.5 Header, footer, banner

- Session header: `============================ rpmcrab session starts ============================`
  (rule width honours `$COLUMNS`, else the tty, else 80), then the version
  line `rpmcrab: X.Y.Z`, a `configuration:` block listing each loaded config indented four
  spaces, an optional `rpmlintrc:` block, then `checks: N, packages: M`.
  The banner identifies rpmcrab itself with its own crate version, not the
  reference (nobody greps for that part); the difference is recorded in
  `tests/parity/divergences.toml`.
  `checks: N` is the configured `Checks` list length, not the number of checks
  that ran: the reference computes it as `len(self.config.configuration['Checks'])`
  (`lint.py:272`), so `--checks` narrowing and `--errors-only` do not change it.
- Footer: `{p} packages and {s} specfiles checked; {E} errors, {W} warnings, {f} filtered; has taken {t:.1f} s`,
  space-padded inside an `=`-rule. `I:` findings are counted nowhere in the
  footer. The reference footer also totals badness and prints a
  `Badness {b} exceeds threshold {t}, aborting.` banner; rpmcrab prints
  neither, and no threshold exists (ledgered in
  `tests/parity/divergences.toml`).

### 4.6 Exit codes

Severity means what it says: **any printed error fails the run by
default.** There is no forced-permissive default, no
`PermissiveByDefault` or `BadnessThreshold` key, no exit 66
(over-threshold abort) and no exit 65 ("every error was a strict
promotion" split). `-P/--permissive` is an explicit opt-in only: errors
print but the run exits 0. `-s/--strict` is pure level promotion: W/I
findings print as E and therefore fail with 64 like any other error.
A config carrying `BadnessThreshold` or `PermissiveByDefault` draws a
warning on stderr and the key is ignored.

| Situation | Code |
|-----------|-----:|
| Clean, or warnings / infos only | 0 |
| Any error printed (default mode) | 64 |
| Any error printed, `-P/--permissive` passed | 0 |
| Internal crash reading a package | 3 (fatal-continue: reported, run continues, `rpmlint#1595`) |
| Nonexistent positional or `-c` path | 2 |
| Fatal setup error: unreadable config, invalid config contents, invalid `Filters` or `SkipPackagePatterns`, rpmdb open failure, JSON hand-back failure | 1 |
| Config file is not valid TOML | 4 |
| Bare invocation / `--help` | 0 (prints help) |
| `-p` / `-e` | 0 |
| SIGINT | 130 |

A fatal per-package result dominates: if any package failed to open, the
exit code is 3 even when errors were also printed — the batch ran to
completion, so the unreadable input is the load-bearing fact.

### 4.7 Configuration semantics

- **TOML only.** No ini parser.
- Search order: packaged `configdefaults.toml`; then `<xdg_config_dir>/rpmlint/*toml`
  (glob is `*toml`, **not** `*.toml`), `sorted()`; then `-c/--config` (file, or
  directory → `*.toml`). Then a **stable** 3-way sort: `configdefaults` → 0,
  other → 1, name containing `.override.` → 2.
- Merge is recursive. **Lists union-append + dedup** for normal files but are
  **replaced wholesale** for `*.override.*` files; scalars are overwritten by
  later files. This is why `Checks` accumulates to 43. A scalar where a list
  key is expected is a fatal configuration error, not a silent empty list.
- Autoloading disabled by `CONFIG_DISABLE_AUTOLOADING` and
  `PYTEST_XDIST_TESTRUNUID`. Upstream's scoring files (`scoring.toml`,
  `scoring-strict.override.toml`) are skipped on the autoload path, with a
  stderr warning: shipped configs carry no `[Scoring]` table (§4.9), and a
  co-installed rpmlint's copies in the XDG config dir would silently
  re-promote calibrated warnings to errors. An explicit `-c/--config`
  naming one still loads it.

### 4.8 `rpmlintrc`

Two directives only, recognised by regex: `addFilter(r"…")` and
`setBadness('name', N)`. `setBadness` is parsed and ignored — each
occurrence draws a stderr warning — because badness does not adjust
finding levels; it never reaches `Scoring`. Each occurrence is also
recorded at load and reported after the run as a
`rpmlintrc-uses-setbadness` warning (one per line matching
`^\s*setBadness`), outside the `--ignore-unused-rpmlintrc` gate;
`SourceCheck` reports the same tag for a `setBadness` line in an
rpmlintrc file carried in a source package, deduplicated by file name
against the loaded files.

**Auto-discovery is an openSUSE rewrite of upstream** (`lint.py`, `+-` diff).
When no `-r/--rpmlintrc` is given, and unless `PYTEST_XDIST_TESTRUNUID` is set:

1. **The `RpmlintrcSearchPaths` locations are searched first, always** (not
   just for a single positional): by default `/home/abuild/rpmbuild/SOURCES`
   and `/usr/src/packages/SOURCES/`, each globbed for `*.rpmlintrc` then
   `*-rpmlintrc`, sorted. This is why OBS builds pick up
   `$SOURCES/<pkg>-rpmlintrc`.
2. Only if that found nothing, every positional argument is consulted in
   turn: a file argument contributes its directory, a directory argument
   contributes itself, each globbed (`*.rpmlintrc` then `*-rpmlintrc`,
   sorted), and the combined results are deduplicated by path, so an
   rpmlintrc shared by several arguments loads once. (Upstream consults a
   lone positional argument only, `lint.py:198-224`; issue #830.)
3. **Multiple rpmlintrc files are all loaded**, with a stderr warning
   `There are multiple items to be loaded: …`. (Upstream instead refuses and
   prints `…ignoring them…` — a real message-text difference.)

The session header then prints a `rpmlintrc:` line followed by each loaded file
indented four spaces (upstream prints a single `rpmlintrc: <file>`).

### 4.9 Scoring overrides

Badness as a number does not exist: it is not stored on findings, not
rendered, not totalled, and no threshold exists. The `[Scoring]`
machinery is a level-promotion override only: a check whose
`[Scoring]` value is a **positive** number is promoted to `E`. A value of 0 or negative is
inert — **configured badness only ever promotes** (the reference
downgrades an `E` to `W` at `Scoring` 0; rpmcrab does not). Findings
not in `[Scoring]` keep their emitted level. `--strict` likewise only
promotes (W/I print as `E`). Shipped configurations carry no
`[Scoring]` entries, and upstream's scoring files are not autoloaded
(§4.7), so a finding's default level is its emitted level.

**`[SeverityOverrides]`** (finding name → `E`/`W`/`I` or long form, case-insensitive; upstream rpmlint#1335, no 2.10.0 counterpart) is the final word on a finding's level, applied **after** scoring and strict promotion:
- The override rewrites the level only, in either direction.
- `Filters` regexes and `--format json` see the overridden level: suppression matches on the post-override `level.letter()`, and JSON `level` is rendered from the rewritten finding.
- Checks emit finding tags ad hoc, so a name that never matches an emitted finding is accepted at load and warned on stderr after the run — the typo signal. A non-table `SeverityOverrides` value is a fatal configuration error, like every other table key.
One mechanism sits after even the override: the build-env severity cap (§5), which no promotion or override can raise back to `E`.

### 4.10 CLI flags

The CLI is the deliberate exception to §3.2's contract rule: it follows
rpmlint PR #1595, not the `opensuse` branch's option design. The pinned
branch's option surface carries illogical aliases (`--file`, `--info`) and a
misleading `--profile`; straightening them is a designed divergence, ledgered
per flag. Positionals (with per-arg `*`/`?` globbing, re-expanded and
sorted, only `.rpm`/`.spm`/`.spec`), `-V/--version`, `-c/--config`,
`-e/--explain`, `-r/--rpmlintrc` (repeatable), `-v/--verbose`,
`-p/--print-config`, `-i/--installed`, `-t/--time-report`,
`-j/--jobs` (default: machine parallelism; `≤ 0` coerces to 1; capped at the task count and machine parallelism),
`--ignore-unused-rpmlintrc`, `--checks`, `-s/--strict`, `--errors-only`,
`-P/--permissive` (mutually exclusive with `-s`), `--format` (`text` default,
`json`; overrides the `OutputFormat` config key; unknown values exit 2; §5).
Deliberately **not** accepted: `-T/--profile` (misleading) and the
illogical `--file` alias (`-r` is the spelling). `--info` is accepted
as a visible alias for `-v/--verbose`: OBS invokes `rpmlint --info`, so
drop-in replacement requires it.
**`--errors-only`** (upstream rpmlint#134) skips warning-only checks entirely,
for post-build runs that only care about errors. CLI-only
(the filter lives in check loading, `check::load_with`). The filter is a
**static pre-scoring bound** on each check's declared `max_severity`,
verified against the emitted levels the severity inventory derives
(`crates/rpmcrab-core/tests/severity_inventory.rs`): a warning-only check
is kept when a runtime promotion (`Scoring>0`, severity overrides) raises
one of its tags to Error, decided through the generated check→tags table
(`crates/rpmcrab-core/src/check_tags_generated.rs`); a check with an
unresolvable emission site is kept whenever any promotion is configured.
With no promotion configured, such a check is still skipped: an
unresolvable site could emit E, but the filter cannot see it.
`--strict` promotes every finding to E at emit time, so under `--strict`
the effective maximum of every check is Error and the filter is disabled —
combining `--strict --errors-only` runs everything.
The header still reports the configured check count (§4.5). The
`unused-rpmlintrc-filter` audit only sees findings that ran: a pattern naming a
skipped check's finding reports as unused. Selecting only warning-only checks
with `--errors-only` warns (`--errors-only skipped every selected check,
nothing to run`) instead of silently exiting 0.

The SUSE-only **`-m/--mini-mode`** flag (absent upstream) sets
`config.mini_mode`. It makes `TagsCheck` skip
the enchant spellchecker and `SpecCheck` skip `_check_specfile_error` and
`_check_invalid_url` (`SpecCheck.py:226-228`). The `rpmlint-mini` wrapper
always passes it (`rpmlint.real --mini-mode --time-report "$@"`), so it is live
in every bootstrap build root. rpmcrab must accept the flag and port the three
guards: accepting-and-ignoring would emit `spelling-error` / `specfile-error` /
`invalid-url` findings that real rpmlint suppresses. A port that rejects the
flag breaks `rpmlint-mini` outright.

### 4.11 Flavors

rpmcrab controls flavor-specific behavior with a single config key, and
ships one vendored data set: the SUSE flavour's.

- **Key:** `Flavor` (top-level TOML key, case-insensitive value).
- **Values:** `"opensuse"` (default), `"slfo"`, `"generic"`.
- **Semantics:** Unknown values warn and fall back to `"opensuse"`
  (defensive: fail closed on config the code does not understand).
- **No auto-detection.** rpmcrab lints arbitrary packages, often cross-distro
  (a Tumbleweed host linting SLFO packages). Flavor is a property of the
  *target*, not the host, so it is explicit config.
- **Vendored data.** The shipped tree carries one vendored data set — the
  openSUSE data (`crates/rpmcrab-core/data/distro/opensuse/`, vendored
  from upstream's `opensuse` branch) — and the SUSE flavors (`opensuse`,
  `slfo`) select it. `"generic"` is the non-SUSE configuration: no
  vendored set, builtin defaults plus user config. The key, the pre-pass
  that reads it, `Config::is_slfo()` / `Config::is_suse_flavor()` and the
  divergence ledger's `flavor` gating form the mechanism a future
  flavour plugs into with its own vendored set.

Flavor selects the vendored data set and the configured check list.
Severity recalibrations are unconditional unless a finding is
flavor-gated by its tracking issue: the identity tags
(`hardcoded-vendor-tag`, `hardcoded-packager-tag`,
`hardcoded-distribution-tag`, #1788) error under the SUSE flavors and
preserve the pre-existing behaviour under `generic`.

**SLFO divergences.** The reference maintains separate git branches for
distribution flavors (`opensuse`, `opensuse-slfo-1.2`,
`opensuse-slfo-main`). Candidate divergences from the SLFO branches
(issue #714):

| # | Candidate | Verdict | Reason |
|---|-----------|---------|--------|
| 1 | `post-without-tmpfile-creation` (W finding) | **REJECTED** | The `%tmpfiles` macro is a noop via systemd triggers (issue #1374); the check fires false positives on correct packages. Do not implement. |
| 2 | `binary-in-etc` flags `/usr/etc/` | **REJECTED** | The opensuse branch covers `/usr/etc/`; the SLFO branches do not. The opensuse behavior is correct. Do not gate. |
| 3 | `file-contains-date-and-time` / `file-contains-current-date` W→E | **REJECTED** (issue #1180) | W under every flavour, with a package's own SOURCE_DATE_EPOCH stamps exempt: the check's read path yields no content for non-UTF-8 files, so ELF `__DATE__`/`__TIME__` stamps are invisible to it and cannot justify Error. |
| 4 | LogrotateCheck drops `/usr/etc/logrotate.d/` | **REJECTED** | Same as #2: `/usr/etc/` is accepted. Do not gate. |

`missing-call-to-setgroups-before-setuid` carries a uniform `W` in
rpmcrab (fix-and-diverge #743 with a ledger entry); upstream's own
level split (`E if is_uid else W`) is not carried, and it is not a
flavor gate.

**The unified data set.** The one vendored set is the openSUSE
branch's data with the generator's extras applied
(`XinetdDepCheck` and `PAMModulesCheck` in `Checks`, the MinGW
`Filters`, the 59 `BlockedFilters`): the security data covers the
varlink locations and `/usr/etc/sudoers.d`, and the digest records
carry the hash sets Factory ships.

### 4.12 Supported flavors

rpmcrab supports distributions in priority order. The order decides which
consumers a finding must serve to survive:

1. **SUSE (P1).** The primary family: openSUSE, SLFO and SLE consume the
   one vendored data set. Distro configs are vendored in-tree and
   flavor-specific behavior is `Flavor`-gated (§4.11).
2. **Fedora (P2).** Supported, nice to have. No vendored config; findings
   are kept when Fedora's own rpmlint config lets them fire.
3. **Everything else — not considered.** No other flavor is currently
   supported. A new flavor enters support only when a maintainer steps up to
   own that flow end to end (vendored config, parity corpus, drift guard).

Consequence: the **generic/no-overlay flavor is not a supported distro
target** — it carries no vendored data set and no parity corpus; it exists
so flavor-gated findings preserve their generic behaviour outside the SUSE
flavors. "The generic flavor still emits it" is not a valid argument for
retaining a finding when neither SUSE nor Fedora lets it fire. Findings
that fire nowhere in the supported set are dead weight and are removed,
with a ledger entry.

---

## 5. The diverging surface

These **may** change. Each change is its own commit plus a ledger entry (§6)
plus, where one exists, a linked upstream issue.

- **Which checks fire, and at what severity.** False positives are removed;
  false negatives are added. New findings count as divergence, not regression.
- **`--format json`** — the single most valuable *additive* feature. rpmlint has no
  machine-readable output (upstream rpmlint#1156), so every consumer greps human text.
  A stable JSON stream is new surface, added without touching the text format
  (the `OutputFormat` config key selects it when the flag is absent).
  The document is the only thing on stdout in this mode: librpm parses specs
  in-process and a spec can print there while it is parsed (`%{echo:...}`,
  macro lua `print`), so a JSON run is diverted through a child process whose
  stdout is forwarded to stderr and which hands the rendered document back
  through an exclusively created, unpredictably named temporary file whose
  path the parent passes by a hidden flag.
- **A real man page.** rpmlint has none (upstream #1077); rpmcrab ships
  one, generated from the CLI definition by `rpmcrab-gen` and
  drift-checked in CI.
- **Spellcheck backend.** `pyenchant` has no direct Rust equivalent; the
  `spelling-error` check's backend is free to differ or to degrade gracefully.
- **`--time-report` cosmetics** (not consumed by tooling).
- **The program-identity banner.** The session-starts banner and version line
  identify rpmcrab itself (`rpmcrab: X.Y.Z`, the crate's own version), not
  the reference — nobody greps for that part. Recorded in
  `tests/parity/divergences.toml`.
- **`class:` filter patterns** (issue #959). A `Filters` string of the form
  `class:<name>` is class syntax, not a regex: it suppresses exactly the
  findings whose tag belongs to the named defect-pattern class, matched on
  the finding's tag, and an unknown class name is a configuration error at
  Filter construction. The reference compiles every `Filters` string as a
  plain regex. Recorded in `tests/parity/divergences.toml`.

- **The build-env severity cap.** A binary package whose own header
  requires `this-is-only-for-build-envs` — the SUSE marker for packages
  that exist only inside OBS build environments (the `-mini` flavours,
  bootstrap/stage1 helpers, `rpmlint-mini`); nothing provides the name,
  so such a package cannot be installed on a real system — has every
  finding capped at `W`: all findings still fire and print, but none
  can fail the run (exit 64 is driven by printed errors, and a capped
  package prints none). The cap sits in `Filter::add_info` after
  scoring, strict promotion and `[SeverityOverrides]`; `W` and `I`
  findings are byte-identical, and findings not tied to a binary
  package's header (spec inputs, cross-package `after_checks`) are
  unaffected. The reference has no marker semantics and reports the
  same findings at `E`. Recorded in `tests/parity/divergences.toml`.

- **The defect-pattern class** (issue #959). A finding tag whose pattern
  is a decidable defect pattern with a recorded defect history is
  registered once in `crates/rpmcrab-core/data/defect-patterns.toml` —
  tag, class, family, gate shape and provenance — and the registry is the
  single source every consumer reads: JSON output carries `"class"` on
  member findings with a per-class summary count, `-v` descriptions name
  the class and its provenance, and `class:` filter patterns match on the
  registered membership. A member finder's severity follows its gate
  combination: the bare pattern reports at Warning, and a gated form
  reports at the level its Factory corpus measurement earns, with the
  measurement recorded in the divergence ledger (§6). The first gated
  member is `binary-or-shlib-calls-gethostbyname`: a call to the
  legacy resolver family reports at Error when the calling file is
  privileged (setuid/setgid bits or file capabilities) or its package
  ships systemd service or socket units, and at Warning otherwise.

### 5.1 The divergence philosophy

**Divergence is not version-gated** (RFC #2). rpmcrab may diverge from
rpmlint's findings whenever it makes sense, provided every departure is
recorded in the ledger (§6) with justification. The frozen output
contract (§4) stays fixed: the wire format, exit codes, sort order and config
semantics that consumers depend on. A change to *that* is a deliberate
major-version decision.

**Why the corpus matters.** Relaxing the parity requirement does not make
the corpus optional — it is what lets us *measure* per-check false-positive
rates across the distro, so "when it makes sense" is evidence, not vibes. A
check lands with its parity case; where rpmcrab deliberately differs, the
ledger entry records the measured or argued reason.

**Error-fast, but run to completion.** The goal is cold hard facts, not fuzzy
warnings. Every check carries a **measured precision bar** (its FP rate on the
corpus): what measures clean is promoted to error and fails the build; what
does not is demoted or deleted. Every warning is a transit state on the way
to promotion or deletion. But
the linter always **runs to completion** — the whole-report contract and the
footer summary are frozen precisely so batch fixing works; aborting at the
first error breaks that for no gain.

**Hold W/I to the same bar.** Fuzzy warnings are actively harmful to AI
consumers — an agent handed a maybe-warning "fixes" things that are not broken
and generates churn a human must review. The `E`/`W`/`I` taxonomy stays frozen
(the output contract), but `W`/`I` are held to the same precision bar and the
noisy ones are cut, not kept.

**Package-level filtering.** Filtering is scoped per-package and driven by
which checks are enabled, so local and OBS builds stop drifting apart ("always
follow the strictest of the two"). What fails the build is decided by config
(`opensuse.toml`), and the FP bar is enforced in CI so regressions cannot sneak
back in.

**The precision bar needs a distro-scale set.** Hand-written parity cases pin
the frozen surface; they cannot measure a false-positive rate. Promoting a
check to error (or demoting/deleting it) requires its FP rate measured on a
defined distro-scale package set, under a procedure recorded with the
measurement; with no procedure recorded, no promotion happens.

---

## 6. The parity corpus and the divergence ledger

This is the mechanism that makes "don't reproduce bugs, don't silently break"
enforceable.

### 6.1 Corpus layout

`tests/parity/` holds cases. Each case is a directory with the input(s) (an
`.rpm` or `.spec`, pinned by sha256), the config set, the exact `argv`, and the
expected `stdout`/`stderr`/exit code. A `manifest.toml` indexes them with a
discriminator:

- `kind = "captured"` — expected output comes **only** from running real
  rpmlint 2.10.0, recorded by `scripts/capture-parity.sh` (which sanitizes
  hosts/paths and runs a hard leak gate). Captured expectations are **never
  hand-edited** — hand-editing turns a parity test into a snapshot test that
  catches nothing.
- `kind = "synthetic"` — a fabricated package identity plus a hand-written
  expectation.

### 6.2 The ledger

`tests/parity/divergences.toml` is machine-enforced. The `parity` CI job runs
rpmcrab on each case and diffs. Any difference is either:

- a recorded entry — `{ case, check, kind, reason, since }`, with optional
  `upstream` — or
- a recorded entry — `{ case, check, kind, reason, since }` (plus optional
  `upstream`, linking the upstream issue/PR when the divergence is tracked
  there) — or
- a **failure**.

You cannot ship a behavioural change without writing down why. This is the
executable form of "records deliberate decisions". The `kind` taxonomy and the
required/optional fields are documented in `tests/parity/README.md`; whether
entries must carry an upstream link is still undecided (rpmcrab#56).

Entries live with their owner — one file per check or run topic in
`crates/rpmcrab-core/data/divergences/` — and `scripts/generate-divergences-ledger.py`
assembles them into the ledger; the `python-drift` CI job keeps the
committed aggregate in step with the sources.

---

## 7. Architecture

### 7.1 Crates

Virtual workspace, `resolver = "3"`, members under `crates/`, `[lints]
workspace = true`, `unsafe_code = "forbid"`, no `[workspace.dependencies]`.
The declared `rust-version` tracks the geckonia toolchain floor
(1.100.1, edition 2024, aligned with geectl/freshcrab/bugwarden):
consuming the geectl workspace crates requires it, and resolver 3
keeps `cargo update` from raising it implicitly through dependency
selection. Exact workflow toolchain pins must not sit below it;
`scripts/check-tool-pins.py` enforces that.

- **`rpmcrab-core`** — the domain, no CLI concern. RPM model (via `librpm`),
  config loader+merger, filter/suppress engine, scoring, the report renderer,
  the check registry and all checks, and the external-tool probes.
- **`rpmcrab`** — lib + bin. The clap CLI replicating every rpmlint flag, the
  exit-code mapping, signal handling, and the feature-gated `rpmcrab-gen`
  generator, which emits the man page and shell completions checked in under
  `crates/rpmcrab/{man,completions}` (drift enforced by the
  `assets-drift` step in the `rust` CI job). `release.yml` ships the
  assets in the release tarball at `man/` and `completions/` beside the
  binary, `LICENSE` and `README.md`.

Dependency direction is one-way (`rpmcrab → rpmcrab-core`), enforced by
`scripts/check-rust-layering.sh`.

### 7.2 Check registry

Checks are keyed by the **exact Python module name** (`FilesCheck`,
`TagsCheck`, …) so a `Checks = ["FilesCheck", …]` list in TOML resolves by
name, unchanged. The default `Checks` list mirrors `configdefaults.toml`.

*Convention.* Shared check
helpers — path/mode predicates, tag readers, anything two checks would
otherwise each write — live in one shared module. A new check reuses them;
new shared logic goes there, not in the check. The 43 ports must not invent
43 variants of the same predicate.

### 7.3 openSUSE checks and the plugin departure

openSUSE appends 15 checks (`BrandingPolicyCheck`, `FilelistCheck`,
`PolkitCheck`, …) that exist only in its tree. rpmcrab **vendors** them under
`checks::opensuse` with the same names, **excluded** from the default list, so
the shipped `opensuse.toml` appends them unmodified and the run still prints
`checks: 43`.

**Departure:** rpmcrab cannot `importlib` an arbitrary third-party check
module. A check not built in cannot be registered. This is recorded because it
is a real loss of rpmlint capability, accepted because a stable Rust plugin ABI
is not worth the cost for a lint-rule interface. If a genuine need for external
checks appears, revisit as an additive feature.

### 7.4 External tools

Header, file-list and rpmdb reads go through **`librpm`** (§3.1).
**Payload extraction** is native pure-Rust code (`pkg/extract.rs`): container
parse via the `rpm` crate, in-stream decompression (gzip/xz/zstd), direct newc
cpio materialization. The binding's
`archive::PackageReader` is unusable for compressed payloads (§3.1).
ELF binary analysis uses the pure-Rust `goblin` crate (section/program
headers, dynamic section, symbols) and `gimli` for DWARF — in-process,
faster, and more reliable than parsing subprocess text. `checkbashisms`,
`desktop-file-validate`, `appstreamcli`
and `file` are invoked as subprocesses on extracted files, matching rpmlint's
own dependencies (they are already `Requires:` of the openSUSE package). All
invocations go through shared quoting/path helpers with golden tests.

### 7.5 The package model

`Pkg` is the binary-RPM model (file-backed or installed). *Where its bytes
come from* is a closed set for the situations the reference actually
distinguishes, so it is represented as one: a `PkgSource` sum type, not
separate fields whose combinations the type system cannot check.
The variants follow the situations the reference actually distinguishes, so
the reference's `extracted` flag is a total function of the variant — no flag
field remains. The one extra variant is test-only and never surfaces in
production reads:

- `Extracted { dir, tempdir }` — payload unpacked into an owned tempdir
  (removed on drop);
- `Installed` — an installed package (`extracted` true);
- `LiveRoot` — a file package with `ExtractDir='/'` (`extracted` false);
- `CleanedUp` — the tempdir was dropped; reads fail to `''`, exactly as the
  reference's post-cleanup reads do;
- `Sandboxed { dir, tempdir }` — `#[cfg(test)]`-only: a header-only test open
  with no extraction. Reads resolve against an owned empty sandbox tempdir
  (removed on drop), so the test stays hermetic; `extracted` is false, as no
  extraction ran.

`Installed` and `LiveRoot` both read from the live filesystem, but they stay
separate variants because the reference reports different `extracted` values
for them — collapsing them would reintroduce the flag the sum type exists to
remove. Nothing outside the `pkg` module distinguishes the states by field
inspection, so a read can never silently fall back to the host filesystem
again.

The `.spec` model is a **separate struct**, not more `Option` fields on `Pkg`.
A spec is text with line numbers, not an RPM with a payload, and the reference
keeps them as separate classes (`Pkg` vs `FakePkg`) with a separate dispatch
hook: `check_spec` is dispatched on holding a `FakePkg`, *not* on `is_source`
(which is about src.rpms). The lint loop dispatches on
`enum Package { Rpm(Pkg), Spec(SpecPkg) }`, and the `Check` trait carries
`check_spec` for it, so `Pkg` has no second personality.

There is one named-durations type (insertion-ordered, like the reference's
dict): `Pkg.timers` and the lint loop's accumulator share it.

---

## 8. The 43-check inventory

openSUSE runs **43** checks: 28 from the reference's `configdefaults.toml`
plus the 15 that `opensuse.toml` appends (`BashismsCheck`,
`TmpFilesCheck`, `SysVInitOnSystemdCheck`, `SharedLibraryPolicyCheck`, and
the 11 openSUSE-only modules `BrandingPolicyCheck`, `DeviceFilesCheck`,
`FileDigestCheck`, `FilelistCheck`, `KMPPolicyCheck`, `PolkitCheck`,
`SystemdInstallCheck`, `SystemdTmpfilesCheck`, `SUIDPermissionsCheck`,
`WorldWritableCheck`, `AtomicUpdateCheck`). The distro config ships in the
openSUSE package, not in the reference repo. The run header prints
`checks: 43`.

| Check | rpmcrab status |
|---|---|
| `AlternativesCheck` | **ported** |
| `AppDataCheck` | **ported** |
| `BinariesCheck` | **ported** |
| `BuildRootAndDateCheck` | **ported** |
| `ConfigFilesCheck` | **ported** |
| `DBusPolicyCheck` | **ported** |
| `DuplicatesCheck` | **ported** |
| `DocCheck` | **ported** |
| `ErlangCheck` | **ported** |
| `FHSCheck` | **ported** |
| `FilesCheck` | **ported** |
| `IconSizesCheck` | **ported** |
| `I18NCheck` | **ported** |
| `LibraryDependencyCheck` | **ported** |
| `LogrotateCheck` | **ported** |
| `MenuCheck` | **ported** |
| `MenuXDGCheck` | **ported** |
| `MixedOwnershipCheck` | **ported** |
| `PkgConfigCheck` | **ported** |
| `PostCheck` | **ported** |
| `PythonCheck` | **ported** |
| `SELinuxIndependentModuleCheck` | **ported** |
| `SignatureCheck` | **ported** |
| `SourceCheck` | **ported** |
| `SpecCheck` | **ported** |
| `TagsCheck` | **ported** |
| `ZipCheck` | **ported** |
| `ZyppSyntaxCheck` | **ported** |
| `BashismsCheck` | **ported** |
| `TmpFilesCheck` | **ported** |
| `SysVInitOnSystemdCheck` | **ported** |
| `SharedLibraryPolicyCheck` | **ported** |
| `BrandingPolicyCheck` | **ported** |
| `DeviceFilesCheck` | **ported** |
| `FileDigestCheck` | **ported** |
| `FilelistCheck` | **ported** |
| `KMPPolicyCheck` | **ported** |
| `PolkitCheck` | **ported** |
| `SystemdInstallCheck` | **ported** |
| `SystemdTmpfilesCheck` | **ported** |
| `SUIDPermissionsCheck` | **ported** |
| `WorldWritableCheck` | **ported** |
| `AtomicUpdateCheck` | **ported** |

Two more reference modules are **ported** but sit outside the 43: the
reference ships `PAMModulesCheck` and `XinetdDepCheck` as modules enabled
by neither `configdefaults.toml` nor `opensuse.toml`; rpmcrab ports them
anyway (registered in `crates/rpmcrab-core/src/checks/`, selectable via
`Checks`) and enables both in its bundled configs as deliberate
divergences (ledgered in `tests/parity/divergences.toml`): the Xinetd
deprecation message is the point of that check, and the PAM authorized
set is derived from the `FileDigestGroup` data `FileDigestCheck`
already consumes. A default rpmcrab run reports `checks: 48`: the 43, those two, `CMakeConfigCheck`, `FileConflictsCheck`, and `ShellSyntaxCheck`, port-only checks with no reference module (run-scoped reconciliation of CMake imported locations, and of co-installable subpackage file lists, against the whole build), enabled in the bundled configs as deliberate divergences (ledgered in `tests/parity/divergences.toml`).
(`InitScriptCheck` is not ported: systemd-only world, issue #214;
`deprecated-init-script` from `SysVInitOnSystemdCheck` is the deprecation
signal. `LSBCheck` is not ported: the LSB effort is defunct and no shipped
config enables the check, issue #483.)
**Intentionally out:** `FileMetadataCheck` — dormant in the reference
(present in the tree, in no `Checks` list); §3.2 says do not port it.
(`AbstractCheck` is a base class and `TmpfilesParser` a parser, not
checks.)

The table is hand-maintained; nothing enforces its rows against the tree.

`add_info` appears 527 times in the pinned `rpmlint/checks/*.py`
(naive `.add_info(` count); the port tracks tag-name parity per check.

A check that panics is contained per package: the package becomes a fatal
result (reported, exit 3 after the batch) and the run continues with the
remaining packages. Swallowing the panic entirely would present incomplete
coverage as a clean run, so the fatal line and the exit code keep the bug
visible; aborting the whole batch on one package's bug would forfeit the
rest. The status differs from the reference's (3 rather than 1 with a
traceback) and is ledgered.

Throughput matters: checks run in parallel, one
package per worker thread (`-j`, defaulting to machine parallelism); the
`&mut self` + `reset()` trait shape is preserved because each worker owns its
check set and resets it between packages. Findings reassemble deterministically
into the frozen order (task-index order, then the frozen sort), so the pool is
a scheduling detail, not a behaviour change.

---

## 9. Versioning and release

`[workspace.package] version` is the single source of truth. Findings may
diverge at any version (§5.1), and the version promises stability for
neither the set of findings nor the *output contract*. A minor bump may
change behaviour substantially, including a deliberate change to the
frozen output contract. A major bump is reserved for an utter breaking
change, such as dropping rpmlint compatibility entirely. **1.0** is an
ordinary version under this scheme: it marks no substitutability proof
and gates nothing. Tags are `vX.Y.Z`. Distribution is primarily the OBS
package (`rpmcrab`, plus an `rpmcrab-mini` build-root flavour mirroring
`rpmlint-mini`); crates.io is the secondary channel, and the
`rpmcrab-core` crate there is not kept current. The release workflow
ships two target assets, `x86_64-unknown-linux-gnu` and
`aarch64-unknown-linux-gnu`; macOS builds work (§3.1) but no macOS
release asset ships.

Severity calibration: a finding is an error only when it always implies
the damage. Style and judgement findings print as warnings or info;
`missing-call-to-setgroups-before-setuid` prints as a warning wherever
it fires, and only on files installed setuid/setgid (archives excepted):
its symbol pattern cannot tell an identity switch from an effective-id
drop, so it does not always imply the damage. No finding carries or
renders a badness value (§4.1); `[Scoring]` is a promotion-only override
(§4.9).

---

## 10. Security

`unsafe_code = "forbid"` workspace-wide. The sensitive surface is RPM header /
payload parsing of untrusted packages and subprocess execution on paths derived
from package contents; both go through helpers with golden tests. `cargo-deny`
(advisories + licence + source) and CodeQL run in CI. See `SECURITY.md`.

---

## 11. Open questions

1. **Program-identity banner** — decided 2026-10-08: the banner always
   identifies rpmcrab itself (`rpmcrab: X.Y.Z`) instead of being
   parameterized by `argv[0]`; reference emulation does not apply to it.
2. **Spellcheck backend** — decided at Wave 1: degrades gracefully by
   default (`spelling-error` is not emitted; ledgered in
   `tests/parity/divergences.toml`).
3. **rpmdb read fidelity** — installed mode reads the full rpmdb header
   through librpm (`db::Db::find`/`find_glob` in `pkg/installed.rs`) and
   feeds it through the same `Pkg::build` construction as a package file.
   No `rpm -q` subprocess and no ndb reader. An unreadable rpmdb looks
   like an empty one (ledgered in `tests/parity/divergences.toml`).
