# rpmlint-checks parity inventory

`openSUSE/rpmlint-checks` carries the openSUSE extra checks for
rpmlint 1.x on its `master` branch; its `main` branch states the
repository is obsolete and the checks merged into upstream rpmlint
for 2.0. rpmcrab ports the rpmlint 2.10.0 openSUSE flavour (see
`docs/DESIGN.md` section 8), so most rpmlint-checks modules are
covered under their rpmlint 2 names. This inventory records the
mapping and the disposition of every rpmlint-checks tag with no
verbatim rpmcrab counterpart. Issue: rpmcrab#1791.

## Module mapping

| rpmlint-checks module | rpmcrab check |
|---|---|
| BashismsCheck | BashismsCheck |
| BrandingPolicyCheck | BrandingPolicyCheck |
| Check4Xinetd | XinetdDepCheck |
| CheckBuildDate, CheckBuildRoot | BuildRootAndDateCheck |
| CheckCommonFiles | DocCheck, FilesCheck (partial, see below) |
| CheckCronJobs, CheckDBUSServices, CheckPAMModules, CheckPolkitPrivs, Permissions | FileDigestCheck whitelist groups, PAMModulesCheck, PolkitCheck |
| CheckDBusPolicy | DBusPolicyCheck |
| CheckDeviceFiles | DeviceFilesCheck |
| CheckExecDocs | DocCheck |
| CheckFilelist | FilelistCheck |
| CheckIconSizes | IconSizesCheck |
| CheckLogrotate | LogrotateCheck |
| CheckPkgConfig | PkgConfigCheck |
| CheckRCLinks | SysVInitOnSystemdCheck (partial, see below) |
| CheckSUIDPermissions | SUIDPermissionsCheck |
| CheckSysVinitOnSystemd | SysVInitOnSystemdCheck |
| CheckSystemdInstall | SystemdInstallCheck |
| CheckUpdateAlternatives | AlternativesCheck |
| CheckWorldWritable | WorldWritableCheck |
| DuplicatesCheck | DuplicatesCheck |
| ErlangCheck | ErlangCheck |
| KMPPolicyCheck | KMPPolicyCheck |
| LibraryPolicyCheck | SharedLibraryPolicyCheck, BinariesCheck |
| MixedFileOwnerships | MixedOwnershipCheck |
| TmpFilesCheck | TmpFilesCheck, SystemdTmpfilesCheck |
| Whitelisting, WhitelistingCheckBase | FileDigestCheck |
| experimental/CheckStaticLibraries, experimental/CheckUnusedLibs | not ported (see below) |
| obsolete/DesktopTranslationCheck | not ported (see below) |

## Renamed tags

The whitelist tags are renamed per group in FileDigestCheck:
`cronjob-*` to `cron-file-*`, `suse-pam-unauthorized-module` to
`pam-file-unauthorized`, `polkit-*-rules` and
`polkit-changed-rules` to `polkit-file-*`,
`permissions-unauthorized-file` to `permissions-file-unauthorized`,
`suse-dbus-*-service` to `dbus-file-*`, `special-file-*` to the
per-group digest tags. `suse-systemd-shadowed-initscript` is
`systemd-shadowed-initscript`. `device-mismatched-attrs`,
`file-parent-ownership-mismatch` and
`world-writable-mismatched-attrs` keep their names in the staged
descriptions. Library name exceptions from LibraryPolicyCheck
(`libxml2-2` and siblings) are data, not tags.

## Calibration from upstream issues

- rpmlint-checks#72 (false positive): a service deliberately not
  restarted on upgrade uses `%service_del_postun_without_restart`,
  whose expansion names no unit. The bare-colon expansion credits
  `systemd-service-without-service_del_postun`; the daemon-reload
  expansion credits it too. A mark-restart line for another unit
  keeps the finding, as the omission is then selective.
- rpmlint-checks#66 (missing check): a versioned library package
  shipping unversioned `/etc` payload conflicts with its SONAME
  sibling. `shlib-policy-etc-payload` covers `/etc` and `/usr/etc`
  payload in versioned library packages, pinned by the libsemanage
  tests in `shared_library_policy.rs`.
- rpmlint-checks#69 (soname check broken on Tumbleweed) is
  reference evidence only. Soname gating across builds is
  freshcrab#1063 / freshcrab PR #1085 (version bump plus successor
  soname passes; OBS owns ABI, staging owns API); rpmcrab does not
  duplicate that gate. The rpmcrab soname definition
  (`shlib-policy-name-error` and the shared-library policy naming
  scheme) judges one package against its own SONAME, which matches
  the freshcrab rule that a successor soname needs a successor
  package name; no divergence in definition was found.

## Implemented from this inventory

- `package-with-huge-translation` (DocCheck): language files at
  least half the payload and over 100 KiB, with a non-language
  remainder over a twentieth, draw the `-lang` split advice. The
  huge-docs numerator excludes translations, so without this
  finding a mostly-translation package drew no split advice.

## Not ported, with reasons

- `generic-build-instructions`: keyed on MD5 digests of the
  generic FSF INSTALL text; current RPM headers store SHA-256
  file digests, so the hash list matches nothing.
  `install-file-in-docs` covers the name-based signal.
- `duplicated-file-gpl-v2`, `duplicated-file-gpl-v3`: commented
  out upstream; licence files ship with the package by policy.
- `non-linux-readme`: name-based bloat advice for README files
  for other platforms; no defect, and cross-platform
  documentation is shipped deliberately in some packages. No
  merit at Warning.
- `tmpfile-not-ghost`: fires on every real directory a
  tmpfiles.d entry also declares, which is normal packaging;
  upstream rpmlint 2 dropped it.
- `suse-missing-rclink`: rc symlinks are SysV-era; the
  systemd-only policy deleted InitScriptCheck (rpmcrab#214).
- `file-contains-system-library`: experimental upstream,
  grep-based over archive members; static-library policy is
  covered by `static-library-in-main-or-devel-package` and the
  BinariesCheck archive findings.
- `untranslated-desktop-file`: obsolete upstream;
  `%suse_update_desktop_file` is deprecated and desktop
  translation is handled by the build system.
