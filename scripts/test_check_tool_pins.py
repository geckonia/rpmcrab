#!/usr/bin/env python3
"""Unit tests for check-tool-pins.py. Registry lookups are stubbed."""

import importlib.util
import tempfile
import unittest
from pathlib import Path

_spec = importlib.util.spec_from_file_location(
    "check_tool_pins", Path(__file__).with_name("check-tool-pins.py")
)
_mod = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_mod)

CI = """\
jobs:
  parity:
    steps:
      - name: Install uv
        uses: astral-sh/setup-uv@36300bab3f61b84e19f32b6bd26b7897f3c7e951
        with:
          version-file: ".tool-versions"
      - uses: dtolnay/rust-toolchain@e2a55d2ffb04f378e9626c28d38b36d230d1e12f
        with:
          toolchain: "1.99.0"
"""


class CheckToolPinsTest(unittest.TestCase):
    def run_main(self, pins, ci=CI, latest="0.14.0", argv=(), cargo=None):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / ".github/workflows").mkdir(parents=True)
            (root / ".github/workflows/ci.yml").write_text(ci)
            (root / ".tool-versions").write_text(pins)
            (root / "Cargo.toml").write_text(
                cargo
                if cargo is not None
                else '[workspace.package]\nrust-version = "1.99.0"\n'
            )
            saved = _mod.REGISTRIES["pypi"]
            if isinstance(latest, Exception):
                def boom(package):
                    raise latest
                _mod.REGISTRIES["pypi"] = boom
            else:
                _mod.REGISTRIES["pypi"] = lambda package: latest
            try:
                rc = _mod.main(list(argv), root=root)
            finally:
                _mod.REGISTRIES["pypi"] = saved
            return rc, (root / ".tool-versions").read_text()

    def test_current_pin_ok(self):
        rc, _ = self.run_main("uv 0.14.0\n")
        self.assertEqual(rc, 0)

    def test_stale_pin_fails_check_and_bumps_with_fix(self):
        rc, text = self.run_main("uv 0.13.5\n")
        self.assertEqual((rc, text), (1, "uv 0.13.5\n"))
        rc, text = self.run_main("uv 0.13.5\n", argv=["--fix"])
        self.assertEqual((rc, text), (0, "uv 0.14.0\n"))

    def test_ahead_pin_fails_check_skipped_by_fix(self):
        rc, _ = self.run_main("uv 0.15.0\n")
        self.assertEqual(rc, 1)
        rc, text = self.run_main("uv 0.15.0\n", argv=["--fix"])
        self.assertEqual((rc, text), (0, "uv 0.15.0\n"))

    def test_unknown_tool_fails_closed_write_free(self):
        rc, text = self.run_main("uv 0.13.5\nnewtool 1.0.0\n", argv=["--fix"])
        self.assertEqual((rc, text), (1, "uv 0.13.5\nnewtool 1.0.0\n"))

    def test_duplicate_and_malformed_fail(self):
        self.assertEqual(self.run_main("uv 0.14.0\nuv 0.14.0\n")[0], 1)
        self.assertEqual(self.run_main("uv\n")[0], 1)
        self.assertEqual(self.run_main("")[0], 1)

    def test_inline_workflow_version_pin_fails(self):
        ci = CI.replace('version-file: ".tool-versions"', 'version: "0.14.0"')
        self.assertEqual(self.run_main("uv 0.14.0\n", ci=ci)[0], 1)

    def test_inline_pin_spellings_fail_on_separate_action(self):
        # setup-uv keeps version-file, so only the inline-pin
        # guard can trip: single quotes, trailing space, a v
        # prefix and a two-part version are all valid YAML
        # spellings of an exact pin.
        for spelling in (
            "version: '0.14.0'",
            'version: "0.14.0" ',
            "version: v0.14.0",
            "version: 0.14",
        ):
            ci = CI + f"""\
      - uses: some/action@0123456789abcdef0123456789abcdef01234567
        with:
          {spelling}
"""
            self.assertEqual(
                self.run_main("uv 0.14.0\n", ci=ci)[0], 1, spelling
            )

    def test_setup_uv_without_pin_file_fails(self):
        ci = CI.replace('          version-file: ".tool-versions"\n', "")
        self.assertEqual(self.run_main("uv 0.14.0\n", ci=ci)[0], 1)

    def test_diverging_toolchain_pins_fail(self):
        # A two-part spelling diverges just like a three-part
        # one; neither may escape the one-value check.
        for toolchain in ('"1.100.0"', '"1.100"'):
            ci = CI + f"""\
      - uses: dtolnay/rust-toolchain@e2a55d2ffb04f378e9626c28d38b36d230d1e12f
        with:
          toolchain: {toolchain}
"""
            self.assertEqual(
                self.run_main("uv 0.14.0\n", ci=ci)[0], 1, toolchain
            )

    def test_lookup_failure_and_unorderable_fail(self):
        self.assertEqual(
            self.run_main("uv 0.14.0\n", latest=OSError("pypi down"))[0], 1
        )
        self.assertEqual(self.run_main("uv 0.14.0\n", latest="0.15rc1")[0], 1)

    def test_bad_argv(self):
        self.assertEqual(self.run_main("uv 0.14.0\n", argv=["--bogus"])[0], 2)


    def test_toolchain_pin_below_rust_version_fails(self):
        ci = CI.replace("1.99.0", "1.98.0")
        self.assertEqual(self.run_main("uv 0.14.0\n", ci=ci)[0], 1)

    def test_unorderable_or_missing_rust_version_fails_closed(self):
        for cargo in (
            '[workspace.package]\nrust-version = "banana"\n',
            '[workspace.package]\nrust-version = "1.100.1-beta.1"\n',
            '[workspace.package]\nrust-version = 199\n',
            "[workspace.package]\n",
            "not toml [",
        ):
            self.assertEqual(
                self.run_main("uv 0.14.0\n", cargo=cargo)[0], 1, cargo
            )

    def test_rust_version_toml_spellings_parse(self):
        cargo = (
            "[ workspace.package ] # floor\n"
            'rust-version = "1.99.0" # pinned\n'
        )
        self.assertEqual(self.run_main("uv 0.14.0\n", cargo=cargo)[0], 0)


if __name__ == "__main__":
    unittest.main()
