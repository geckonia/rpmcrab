#!/usr/bin/env python3
"""Check every tool pin against its registry; --fix bumps them.

The generic pin mechanism for this repo, mirroring freshcrab's
scripts/check-tool-pins.py: one checker, one weekly bump
workflow (.github/workflows/tool-pin-bump.yml), no per-pin
script or workflow. Pins Dependabot cannot see live in
.tool-versions (the shared asdf/mise pin file; setup-uv reads
its uv entry via version-file) and are listed once in
TOOL_PINS below with their registry. A new tool pin is one
.tool-versions line plus one table row.

Discovery fails closed so pins cannot rot outside the
mechanism: an unknown .tool-versions entry, a duplicate or
malformed line, an exact `version:` input in a workflow (the
bump PAT cannot push workflow files, so inline pins could
never auto-update), or a setup-uv step not reading
.tool-versions all fail. Exact `toolchain:` pins are
deliberate (mutants/release reproducibility), checked for one
value across the workflows and for not sitting below the
workspace `rust-version` in Cargo.toml; Dependabot covers
cargo/actions/docker, the shared toolchain-pin action covers
the dtolnay SHA, and the rpmlint reference SHA in
scripts/setup-rpmlint-ref.sh is a frozen parity contract.

Check mode (freshness) fails on any pin differing from its
registry latest, ahead included. `--fix` rewrites pins behind
their registry, skips ahead pins, and writes nothing on a
hard failure.

Run from the repository root: python3 scripts/check-tool-pins.py [--fix]
"""

import json
import re
import tomllib
import sys
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
USER_AGENT = "rpmcrab-tool-pin-check"

# tool -> (registry, package): every .tool-versions entry must
# be listed here, and every row must be pinned there.
TOOL_PINS = {
    "uv": ("pypi", "uv"),
}

# Exact-pin spellings: optional v prefix, two or more dotted
# numeric parts (v0.14.0, 0.14, 0.14.0.1 all pin exactly).
PIN_VERSION = r"v?\d+(?:\.\d+)+"


def fetch_json(url):
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(request, timeout=30) as response:
        return json.load(response)


def crates_latest(crate):
    return fetch_json(f"https://crates.io/api/v1/crates/{crate}")["crate"][
        "max_stable_version"
    ]


def pypi_latest(package):
    return fetch_json(f"https://pypi.org/pypi/{package}/json")["info"]["version"]


def npm_latest(package):
    encoded = package.replace("/", "%2f")
    return fetch_json(f"https://registry.npmjs.org/{encoded}")["dist-tags"]["latest"]


REGISTRIES = {"crates": crates_latest, "pypi": pypi_latest, "npm": npm_latest}


def version_key(version):
    """Orderable key for a dotted-numeric version, else None."""
    if not re.fullmatch(r"\d{1,18}(?:\.\d{1,18})*", version):
        return None
    return tuple(int(part) for part in version.split("."))


def pin_action(pinned, current):
    """Classify a pin: ok, bump (behind), ahead, or unknown."""
    if pinned == current:
        return "ok"
    pinned_key, current_key = version_key(pinned), version_key(current)
    if pinned_key is None or current_key is None:
        return "unknown"
    width = max(len(pinned_key), len(current_key))
    pinned_key += (0,) * (width - len(pinned_key))
    current_key += (0,) * (width - len(current_key))
    if pinned_key == current_key:
        return "ok"
    return "bump" if pinned_key < current_key else "ahead"


def parse_tool_versions(text):
    """(pins, failures) from .tool-versions content."""
    pins = {}
    failures = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        fields = stripped.split()
        if len(fields) != 2:
            failures.append(f".tool-versions: malformed pin line: {line.strip()!r}")
            continue
        tool, version = fields
        if tool in pins:
            failures.append(f".tool-versions: duplicate pin for {tool}")
            continue
        pins[tool] = version
    return pins, failures


def workspace_rust_version(root):
    """The [workspace.package] rust-version in root/Cargo.toml, else None."""
    cargo = root / "Cargo.toml"
    if not cargo.is_file():
        return None
    try:
        with cargo.open("rb") as handle:
            data = tomllib.load(handle)
    except (OSError, tomllib.TOMLDecodeError):
        return None
    floor = (
        data.get("workspace", {}).get("package", {}).get("rust-version")
        if isinstance(data.get("workspace"), dict)
        and isinstance(data.get("workspace", {}).get("package"), dict)
        else None
    )
    return floor if isinstance(floor, str) else None


def workflow_failures(root):
    """Pins hiding in workflows, outside the bump mechanism."""
    failures = []
    toolchains = set()
    workflows = root / ".github/workflows"
    files = sorted(workflows.glob("*.yml")) + sorted(workflows.glob("*.yaml"))
    for path in files:
        lines = path.read_text().splitlines()
        for index, line in enumerate(lines):
            match = re.fullmatch(
                rf"\s+toolchain:\s*[\"']?({PIN_VERSION})[\"']?\s*(?:#.*)?", line
            )
            if match:
                toolchains.add(match.group(1))
            match = re.fullmatch(
                rf"\s+version:\s*[\"']?({PIN_VERSION})[\"']?\s*(?:#.*)?", line
            )
            if match:
                failures.append(
                    f"{path.name}: exact version pin {match.group(1)} in a"
                    " workflow cannot auto-update (the bump PAT cannot"
                    " push workflow files); pin it in .tool-versions"
                    " and add a TOOL_PINS row in scripts/check-tool-pins.py"
                )
            if "astral-sh/setup-uv@" in line:
                step_indent = len(line) - len(line.lstrip())
                reads_pin_file = False
                for following in lines[index + 1 :]:
                    stripped = following.strip()
                    if not stripped:
                        continue
                    indent = len(following) - len(following.lstrip())
                    if indent <= step_indent and stripped.startswith("- "):
                        break
                    if indent < step_indent:
                        break
                    if re.fullmatch(
                        r"\s+version-file:\s*[\"']?\.tool-versions[\"']?\s*(?:#.*)?",
                        following,
                    ):
                        reads_pin_file = True
                        break
                if not reads_pin_file:
                    failures.append(
                        f"{path.name}: setup-uv step does not read"
                        " .tool-versions (version-file); its uv pin"
                        " would float or rot outside the mechanism"
                    )
    floor = workspace_rust_version(root)
    if floor is None or version_key(floor) is None:
        failures.append(
            "Cargo.toml: no orderable workspace rust-version found;"
            " exact toolchain pins cannot be checked against the floor"
        )
        floor = None
    else:
        for toolchain in sorted(toolchains):
            action = pin_action(toolchain.lstrip("v"), floor)
            if action == "bump":
                failures.append(
                    f"exact toolchain pin {toolchain} is below the"
                    f" workspace rust-version {floor}; bump the pin"
                    " with the floor"
                )
            elif action == "unknown":
                failures.append(
                    f"exact toolchain pin {toolchain} cannot be ordered"
                    f" against the workspace rust-version {floor}"
                )
    if len(toolchains) > 1:
        failures.append(
            "exact toolchain pins diverge across workflows:"
            f" {', '.join(sorted(toolchains))}"
        )
    elif toolchains and floor is not None and not failures:
        print(f"ok: exact toolchain pin {toolchains.pop()} (deliberate, in sync)")
    return failures


def main(argv=None, root=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv not in ([], ["--fix"]):
        print("usage: check-tool-pins.py [--fix]", file=sys.stderr)
        return 2
    fix = argv == ["--fix"]
    root = ROOT if root is None else root
    pin_file = root / ".tool-versions"
    text = pin_file.read_text()
    pins, failures = parse_tool_versions(text)
    failures += workflow_failures(root)
    for tool in sorted(set(pins) - set(TOOL_PINS)):
        failures.append(
            f".tool-versions: {tool} has no registry check;"
            " add a TOOL_PINS row in scripts/check-tool-pins.py"
        )
    for tool in sorted(set(TOOL_PINS) - set(pins)):
        failures.append(f".tool-versions: {tool} pin missing")
    bumps = []
    for tool in sorted(set(pins) & set(TOOL_PINS)):
        registry, package = TOOL_PINS[tool]
        label = f"{tool} ({registry} {package})"
        pinned = pins[tool]
        try:
            current = REGISTRIES[registry](package)
        except Exception as error:
            failures.append(f"{label}: registry lookup failed: {error}")
            continue
        if not isinstance(current, str) or not current:
            failures.append(f"{label}: registry returned no latest ({current!r})")
            continue
        action = pin_action(pinned, current)
        if action == "ok":
            print(f"ok: {label} pinned {pinned}, registry latest {current}")
        elif action == "ahead":
            print(
                f"ahead: {label} pinned {pinned}, registry latest"
                f" {current} (declared, awaiting publication)"
            )
            if not fix:
                failures.append(
                    f"{label}: pinned {pinned} != registry latest {current}"
                )
        elif action == "unknown":
            failures.append(
                f"{label}: cannot order pinned {pinned} against"
                f" registry latest {current}; bump the pin manually"
            )
        elif fix:
            text, count = re.subn(
                rf"(?m)^({re.escape(tool)}[ \t]+)\S+([ \t]*)$",
                rf"\g<1>{current}\g<2>",
                text,
            )
            if count != 1:
                failures.append(
                    f"{label}: expected one .tool-versions line, rewrote {count}"
                )
                continue
            bumps.append((label, pinned, current))
        else:
            print(f"STALE: {label} pinned {pinned}, registry latest {current}")
            failures.append(
                f"{label}: pinned {pinned} != registry latest {current}"
            )
    if failures:
        print("\ntool pins need attention:", file=sys.stderr)
        for failure in failures:
            print(f"  - {failure}", file=sys.stderr)
        return 1
    if fix and bumps:
        tmp = pin_file.with_name(pin_file.name + ".pin-bump-tmp")
        try:
            tmp.write_text(text)
            tmp.replace(pin_file)
        except OSError:
            tmp.unlink(missing_ok=True)
            raise
        for label, old, new in bumps:
            print(f"bumped: {label} {old} -> {new}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
