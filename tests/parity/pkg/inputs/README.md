# Test fixture RPMs

This directory contains **hand-built fixture RPMs** for unit tests. These are
NOT distro packages — they are minimal RPMs crafted specifically for testing,
each exercising a particular check behavior.

## Fixtures

| File | Purpose |
|  | Rich deps , , nested,  (#49/#429) |
|------|---------|
| `fcprobe-1-1.noarch.rpm` | Hand-built binary-bearing RPM for smoke tests |
| `atomic-post-restart-1.0-1.noarch.rpm` | AtomicUpdateCheck wiring fixture: %post body restarts a service directly (fires scriptlet-service-restart through the check) |
| `atomic-verify-restart-1.0-1.noarch.rpm` | AtomicUpdateCheck wiring fixture: same restart in a %verifyscript body (excluded from the scan, stays quiet) |
| `filescheck-depmod-missing-1.0-1.noarch.rpm` | .ko in non-kernel package, no depmod calls (negative pin for the removed depmod findings) |
| `filescheck-depmod-wrong-1.0-1.noarch.rpm` | .ko in non-kernel package, wrong depmod form (negative pin for the removed depmod findings) |
| `filescheck-devel-1.0-1.noarch.rpm` | devel package file placement |
| `filescheck-deps-ok-1.0-1.noarch.rpm` | Dependency checks |
| `filescheck-scripts-1.0-1.noarch.rpm` | Scriptlet content checks |
| `pem-private-key-fixture-1.0-1.noarch.rpm` | pem-private-key whole-content scan: genuine five-dash header fires, certificate/malformed/text stay silent |
| `w6-sourced-script-1.0-1.noarch.rpm` | sourced-script-with-shebang: profile.d scripts with/without shebang, executable variant, .pm control |
| `postcheck-pretrans-lua-1.0-1.noarch.rpm` | `%pretrans -p <lua>` stays silent (pretrans-not-lua, #140) |
| `ldconfig-test-1.0-1.noarch.rpm` | ldconfig scriptlet handling (#1602) |
| `dbus-parity-1.0-1.noarch.rpm` | DBusPolicyCheck: two `<policy>` elements, one send-allow + one deny-only (issue #58 B1); toxml() detail (B3) |
| `parity-1.0-1.noarch.rpm` | CLI exit-code tests: package with 2 errors for the strict/permissive paths |
| `libnodoc-test-1.0-1.noarch.rpm` | lib package without docs |
| `unexpandedmacro-test-1.0-1.noarch.rpm` | Unexpanded macros in filenames |
| `fsf-address-fixture-1.0-1.noarch.rpm` | incorrect-fsf-address whole-file scan (upstream rpmlint#40): wrong address inside/past the 2048-byte window, plus a silent control |
| `richdep-fixture-1.0-1.noarch.rpm` | Rich deps `(foo or bar)`, `(baz >= 1.0 with baz < 2.0)`, nested, `qux(meta)` (#49/#429) |
| `i18n-two-locale-1.0-1.noarch.rpm` | SUMMARY/DESCRIPTION in C and de: two-entry HEADERI18NTABLE for Pkg::tag_i18n_str (follow-up to #248) |
| `conflictprobe-1.0-1.noarch.rpm`, `conflictprobe-devel-1.0-1.noarch.rpm`, `conflictprobe-1.0-1.src.rpm` | FileConflictsCheck partition guard: both subpackages ship the shared path with differing modes; the source RPM gates the verdict |
| `cmakeprobe-1.0-1.noarch.rpm`, `cmakeprobe-devel-1.0-1.noarch.rpm`, `cmakeprobe-1.0-1.src.rpm` | CMakeConfigCheck partition guard (#1627): export file with two imported locations, one provided by the sibling lib, one by no package; the source RPM gates the verdict |
| `pkgconfigprobe-1.0-1.noarch.rpm`, `pkgconfigprobe-devel-1.0-1.noarch.rpm`, `pkgconfigprobe-1.0-1.src.rpm` | PkgConfigCheck partition guard (#1627): foo.pc covered by the unversioned link, bar.pc only by a versioned soname |
| `menuprobe-1.0-1.noarch.rpm`, `menuprobe-app-1.0-1.noarch.rpm`, `menuprobe-1.0-1.src.rpm` | MenuXDGCheck partition guard (#1627): one desktop credited via a hard Requires edge, one firing both findings |
| `libdepprobe-1.0-1.noarch.rpm`, `libdepprobe-devel-1.0-1.noarch.rpm`, `libdepprobe-1.0-1.src.rpm` | LibraryDependencyCheck partition guard (#1627): .so symlink whose versioned target only the sibling ships |
| `libslpprobe1-1.0-1.noarch.rpm`, `libslpprobe-devel-1.0-1.noarch.rpm`, `libslpprobe1-devel-1.0-1.noarch.rpm`, `libslpprobe1-1.0-1.src.rpm` | SharedLibraryPolicyCheck partition guard (#1627): two -devel pairings with the same lib, one unversioned (fires), one versioned (quiet) |
| `sourceprobe-1.0-1.noarch.rpm`, `sourceprobe-false-1.0-1.noarch.rpm`, `sourceprobe-1.0-1.src.rpm` | SourceCheck partition guard (#1627): binary byte-identical to its source fires prebuilt-binary-shipped, a differing binary stays quiet |
| `python3-pyprobe-consumer-1.0-1.noarch.rpm`, `python3-bar-1.0-1.noarch.rpm`, `python3-pyprobe-consumer-1.0-1.src.rpm` | PythonCheck partition guard (#1627): leftover require on python3-bar, suppressed by the provider's dist-info |
| `spellprobe-1.0-1.noarch.rpm`, `spellprobe-bin-1.0-1.noarch.rpm`, `spellprobe-1.0-1.src.rpm` | TagsCheck spelling partition guard (#1627): Summary names rpmcrab, credited by the sibling's /usr/bin/rpmcrab |
