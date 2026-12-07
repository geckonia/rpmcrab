# A package whose file name is not valid UTF-8

librpm 0.6's decoders **panic** on header data that is not valid UTF-8:
`string_array` does `str::from_utf8(..).expect(..)` and `FileEntry::path` does
`.to_str().expect("file path is not UTF-8")`. Every header read goes through
them, so a package like this one aborts the whole run — a Rust panic, status
101, no report at all.

The reference reads the same package without trouble: it decodes leniently and
carries on (verified against the pinned reference — it reports
`no-signature`, `no-packager-tag`, `no-changelogname-tag`, … and exits 0). For a
non-UTF-8 name in `FILENAMES` the reference additionally reports
`filename-not-utf8`, a finding rpmcrab cannot produce while the safe API panics.

So this is a **robustness fixture, not a parity case**: it is deliberately not in
`tests/parity/cases/`, because rpmcrab cannot lint it. It pins the fatal read —
`(none): E: fatal error while reading …` and exit 3, the same one line and status
the reference emits for a package it cannot read (`lint.py:293-297`).

Which decoder fails depends on the toolchain that built the fixture. rpm 6
writes a stripped-cpio payload, so extraction parses the header with the
pure-Rust `rpm` crate first and fails on the non-UTF-8 BASENAMES entry
(`parsing the rpm container: invalid UTF-8 in tag 1117`) before librpm ever
decodes a file path. An rpm-4-built package with a normal payload takes the
other path instead: librpm panics on the file path and the panic is contained
into `librpm could not decode the package: file path is not UTF-8`. The
one-line, exit-3 shape is the same either way; the cause wording follows the
path taken.

## How it was made

`rpmbuild` refuses to create one (`error: Package …: invalid utf-8 encoding in
Basenames`), which is why legacy packages with such names are rare. So:

1. `build.sh` builds a plain, **unsigned** noarch RPM with one normal file.
2. It then rewrites the base name `placeholder.txt` in place to
   `placeh\xfflder.txt`. `0xff` never forms valid UTF-8, and the substitution is
   the same length, so every offset in the header stays valid.
3. Finally it recomputes the header digests, which the signature region stores
   as lowercase hex, and patches them back — so the package is internally
   consistent and the *only* anomaly is the file name.

Regenerate with `bash tests/fixtures/nonutf8-basename/build.sh` (needs
`rpmbuild`; output lands in `input/`). CI rebuilds it weekly and on fixture changes
(`.github/workflows/fixtures-rebuild.yml`), failing if the rebuild breaks
or the result drifts from the committed RPM. The rebuild is functionally identical
but not byte-identical: rpm orders the signature index entries differently
between runs, so the digest fields land at different offsets and the sha256
below changes. Re-check the sha after regenerating.

`rpm -K` reports the digests OK: every header digest in the signature is
repacked after the rewrite, so the package is internally consistent and
`rpm -qpl` reads it. (A package built on rpm 4.18 reports `DIGESTS NOT OK`
instead — its binary MD5 tag is not repacked — but the header digests
reading needs are correct either way.)

## Provenance

```toml
kind = "synthetic"
rpmlint = "2.10.0"
reference_sha = "84848c05c5571c22274a55ff9afdfe6d88c67dc9"
flavour = "openSUSE"
captured = "2026-09-29"

[[input]]
file = "rpmcrab-nonutf8-1-1.noarch.rpm"
sha256 = "20bbcf700c2fa95beffb86e27dddac8c4cde230abefe48c1e6f4ab3e939f20aa"
```
