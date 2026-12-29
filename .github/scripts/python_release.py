#!/usr/bin/env python3
"""Shared wheel validation and PyPI staging helper for release-python*.yml workflows."""

from __future__ import annotations

import argparse
import email.parser
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import zipfile

EXPECTED_PLATFORMS = {
    "linux-x86_64": (
        re.compile(r"^manylinux_2_28_x86_64$"),
        re.compile(r"^(?:manylinux_2_[0-9]+|manylinux2014|linux)_x86_64$"),
    ),
    "linux-aarch64": (
        re.compile(r"^manylinux_2_28_aarch64$"),
        re.compile(r"^(?:manylinux_2_[0-9]+|manylinux2014|linux)_aarch64$"),
    ),
    "macos-aarch64": (
        re.compile(r"^macosx_[0-9]+_[0-9]+_arm64$"),
        re.compile(r"^macosx_[0-9]+_[0-9]+_arm64$"),
    ),
    "macos-x86_64": (
        re.compile(r"^macosx_[0-9]+_[0-9]+_x86_64$"),
        re.compile(r"^macosx_[0-9]+_[0-9]+_x86_64$"),
    ),
    "windows-x86_64": (
        re.compile(r"^win_amd64$"),
        re.compile(r"^win_amd64$"),
    ),
    "windows-aarch64": (
        re.compile(r"^win_arm64$"),
        re.compile(r"^win_arm64$"),
    ),
}


def semver_to_pep440(version: str) -> str:
    m = re.fullmatch(
        r"([0-9]+\.[0-9]+\.[0-9]+)(?:-(alpha|beta|rc|dev)(?:\.?([0-9]+))?)?",
        version,
    )
    if not m:
        sys.exit(f"ERROR: unsupported Cargo version for PEP 440 wheel mapping: {version!r}")
    base, pre, num = m.groups()
    if pre is None:
        return base
    pre_map = {"alpha": "a", "beta": "b", "rc": "rc", "dev": ".dev"}
    return f"{base}{pre_map[pre]}{int(num or '0')}"


def verify_wheels(args: argparse.Namespace) -> None:
    package_name: str = args.package
    dist_name = package_name.replace("-", "_")
    artifact_prefix: str = args.artifact_prefix
    stage_root: str = args.stage_root
    expected_version = semver_to_pep440(args.pkg_version)
    expected_dist_info = f"{dist_name}-{expected_version}.dist-info"
    whl_re = re.compile(
        rf"^{re.escape(dist_name)}-(?P<ver>[^-]+)-(?P<py>[^-]+)-(?P<abi>[^-]+)-(?P<plat>[^-]+)\.whl$"
    )

    expected_dirs = {f"{artifact_prefix}-{platform}" for platform in EXPECTED_PLATFORMS}
    actual_dirs = set(os.listdir(stage_root)) if os.path.isdir(stage_root) else set()
    if actual_dirs != expected_dirs:
        sys.exit(
            f"ERROR: expected artifact directories {sorted(expected_dirs)!r} in {stage_root}, "
            f"found {sorted(actual_dirs)!r}"
        )

    manifest: dict[str, dict[str, str]] = {}
    seen_filenames: set[str] = set()
    linux_sos: dict[str, str] = {}

    for platform, (req_pat, allow_pat) in EXPECTED_PLATFORMS.items():
        stage_dir = os.path.join(stage_root, f"{artifact_prefix}-{platform}")
        if not os.path.isdir(stage_dir) or os.path.islink(stage_dir):
            sys.exit(f"ERROR: {stage_dir} is not a directory")
        entries = sorted(os.listdir(stage_dir))
        if len(entries) != 1 or not entries[0].endswith(".whl"):
            sys.exit(f"ERROR: expected exactly 1 .whl file in {stage_dir}, found {entries!r}")
        base = entries[0]
        whl_path = os.path.join(stage_dir, base)
        if not os.path.isfile(whl_path) or os.path.islink(whl_path):
            sys.exit(f"ERROR: {whl_path} is not a regular file")
        if base in seen_filenames:
            sys.exit(f"ERROR: duplicate wheel filename across artifacts: {base}")
        seen_filenames.add(base)

        m = whl_re.fullmatch(base)
        if not m:
            sys.exit(f"ERROR: unexpected wheel filename format: {base!r}")
        if m.group("ver") != expected_version:
            sys.exit(
                f"ERROR: wheel '{base}' version {m.group('ver')!r} != expected {expected_version!r}"
            )
        if m.group("py") != "cp311" or m.group("abi") != "abi3":
            sys.exit(
                f"ERROR: wheel '{base}' must target cp311-abi3, got {m.group('py')}-{m.group('abi')}"
            )
        plat_tags = m.group("plat").split(".")
        if not any(req_pat.fullmatch(t) for t in plat_tags):
            sys.exit(
                f"ERROR: wheel '{base}' platform tags {plat_tags!r} missing required tag for {platform}"
            )
        bad_tags = [t for t in plat_tags if not allow_pat.fullmatch(t)]
        if bad_tags:
            sys.exit(
                f"ERROR: wheel '{base}' contains unexpected platform tags {bad_tags!r} for {platform}"
            )

        expected_wheel_tags = {f"cp311-abi3-{t}" for t in plat_tags}
        with zipfile.ZipFile(whl_path) as zf:
            names = zf.namelist()
            meta_paths = [n for n in names if n.endswith(".dist-info/METADATA")]
            wheel_paths = [n for n in names if n.endswith(".dist-info/WHEEL")]
            if meta_paths != [f"{expected_dist_info}/METADATA"]:
                sys.exit(
                    f"ERROR: wheel '{base}' METADATA paths {meta_paths!r}, "
                    f"expected ['{expected_dist_info}/METADATA']"
                )
            if wheel_paths != [f"{expected_dist_info}/WHEEL"]:
                sys.exit(
                    f"ERROR: wheel '{base}' WHEEL paths {wheel_paths!r}, "
                    f"expected ['{expected_dist_info}/WHEEL']"
                )

            meta = email.parser.Parser().parsestr(zf.read(meta_paths[0]).decode("utf-8"))
            if meta.get("Name") != package_name:
                sys.exit(
                    f"ERROR: wheel '{base}' has Name={meta.get('Name')!r}, expected {package_name!r}"
                )
            if meta.get("Version") != expected_version:
                sys.exit(
                    f"ERROR: wheel '{base}' has Version={meta.get('Version')!r}, "
                    f"expected {expected_version!r}"
                )

            wheel_meta = email.parser.Parser().parsestr(zf.read(wheel_paths[0]).decode("utf-8"))
            actual_tags = set(wheel_meta.get_all("Tag") or [])
            if actual_tags != expected_wheel_tags:
                sys.exit(
                    f"ERROR: wheel '{base}' WHEEL Tag headers {sorted(actual_tags)!r} "
                    f"do not match filename tags {sorted(expected_wheel_tags)!r}"
                )

            if args.unpack_linux_so and platform in ("linux-x86_64", "linux-aarch64"):
                arch = platform.removeprefix("linux-")
                out_dir = os.path.join("unpacked-wheels", arch)
                if os.path.exists(out_dir):
                    shutil.rmtree(out_dir)
                os.makedirs(out_dir, exist_ok=True)
                out_root = os.path.realpath(out_dir)
                so_re = re.compile(rf"{re.escape(dist_name)}.*\.so")
                so_paths = []
                for zi in zf.infolist():
                    if zi.is_dir():
                        continue
                    dest = os.path.realpath(os.path.join(out_root, zi.filename))
                    if os.path.commonpath([out_root, dest]) != out_root:
                        sys.exit(f"ERROR: unsafe path {zi.filename!r} in wheel '{base}'")
                    os.makedirs(os.path.dirname(dest), exist_ok=True)
                    with zf.open(zi, "r") as src, open(dest, "wb") as dst:
                        shutil.copyfileobj(src, dst)
                    if so_re.fullmatch(os.path.basename(dest)):
                        so_paths.append(os.path.relpath(dest))
                if len(so_paths) != 1:
                    sys.exit(
                        f"ERROR: expected exactly 1 {dist_name}*.so inside '{base}', "
                        f"found {so_paths!r}"
                    )
                linux_sos[arch] = so_paths[0]
                print(f"Located {arch} wheel ELF: {so_paths[0]}")

        with open(whl_path, "rb") as f:
            digest = hashlib.sha256(f.read()).hexdigest()
        manifest[platform] = {"filename": base, "sha256": digest}
        print(f"Validated {platform}: {base} (sha256:{digest})")

    github_output = os.environ.get("GITHUB_OUTPUT")
    if github_output:
        with open(github_output, "a", encoding="utf-8") as out:
            if args.unpack_linux_so:
                out.write(f"x86_64_so={linux_sos['x86_64']}\n")
                out.write(f"aarch64_so={linux_sos['aarch64']}\n")
            out.write(
                f"wheel_manifest={json.dumps(manifest, sort_keys=True, separators=(',', ':'))}\n"
            )


def stage_publish(args: argparse.Namespace) -> None:
    artifact_prefix: str = args.artifact_prefix
    stage_root: str = args.stage_root
    out_dir: str = args.out_dir

    repo = os.environ["GITHUB_REPOSITORY"]
    github_ref = os.environ["GITHUB_REF"]
    github_sha = os.environ["GITHUB_SHA"]
    tag = os.environ["TAG"]
    built_sha = os.environ["BUILT_SHA"]
    pkg_version = os.environ["PKG_VERSION"]
    manifest = json.loads(os.environ["WHEEL_MANIFEST"])

    if not tag or not built_sha or not pkg_version:
        sys.exit("ERROR: refusing to publish without a validated release tag, version, and commit SHA")
    if github_ref != f"refs/tags/{tag}" or built_sha != github_sha:
        sys.exit(
            f"ERROR: provenance mismatch: GITHUB_REF={github_ref!r}, GITHUB_SHA={github_sha!r}, "
            f"expected refs/tags/{tag} @ {built_sha}"
        )
    if tag != f"v{pkg_version}":
        sys.exit(f"ERROR: release tag {tag!r} does not match package version 'v{pkg_version}'")

    ref_raw = subprocess.check_output(["gh", "api", f"repos/{repo}/git/ref/tags/{tag}"], text=True)
    ref_data = json.loads(ref_raw)
    if not isinstance(ref_data, dict) or ref_data.get("ref") != f"refs/tags/{tag}":
        sys.exit(f"ERROR: unexpected ref response for tags/{tag}: {ref_data!r}")

    obj = ref_data["object"]
    for _ in range(5):
        if obj.get("type") != "tag":
            break
        tag_raw = subprocess.check_output(
            ["gh", "api", f"repos/{repo}/git/tags/{obj['sha']}"],
            text=True,
        )
        obj = json.loads(tag_raw)["object"]

    if obj.get("type") != "commit" or obj.get("sha") != built_sha:
        sys.exit(
            f"ERROR: refs/tags/{tag} resolves to {obj.get('type')}:{obj.get('sha')}, "
            f"expected commit:{built_sha}"
        )

    expected_platforms = set(EXPECTED_PLATFORMS.keys())
    if set(manifest.keys()) != expected_platforms:
        sys.exit(
            f"ERROR: wheel manifest platforms {sorted(manifest.keys())!r} != "
            f"expected {sorted(expected_platforms)!r}"
        )

    expected_dirs = {f"{artifact_prefix}-{platform}" for platform in expected_platforms}
    actual_dirs = set(os.listdir(stage_root)) if os.path.isdir(stage_root) else set()
    if actual_dirs != expected_dirs:
        sys.exit(
            f"ERROR: expected artifact directories {sorted(expected_dirs)!r} in {stage_root}, "
            f"found {sorted(actual_dirs)!r}"
        )

    if os.path.exists(out_dir):
        shutil.rmtree(out_dir)
    os.makedirs(out_dir, exist_ok=True)

    staged_files: set[str] = set()
    for platform in sorted(expected_platforms):
        entry = manifest[platform]
        expected_name = entry["filename"]
        expected_sha256 = entry["sha256"]
        stage_dir = os.path.join(stage_root, f"{artifact_prefix}-{platform}")
        if not os.path.isdir(stage_dir) or os.path.islink(stage_dir):
            sys.exit(f"ERROR: {stage_dir} is not a directory")
        entries = sorted(os.listdir(stage_dir))
        if entries != [expected_name]:
            sys.exit(f"ERROR: {stage_dir} contains {entries!r}, expected [{expected_name!r}]")
        src = os.path.join(stage_dir, expected_name)
        if not os.path.isfile(src) or os.path.islink(src):
            sys.exit(f"ERROR: {src} is not a regular file")
        with open(src, "rb") as f:
            actual_sha256 = hashlib.sha256(f.read()).hexdigest()
        if actual_sha256 != expected_sha256:
            sys.exit(
                f"ERROR: SHA-256 mismatch for {platform} ({expected_name}): "
                f"got {actual_sha256}, expected verified digest {expected_sha256}"
            )
        if expected_name in staged_files:
            sys.exit(f"ERROR: duplicate staged filename: {expected_name}")
        staged_files.add(expected_name)
        shutil.copy2(src, os.path.join(out_dir, expected_name))

    print(f"Staged {len(staged_files)} SHA-256-verified wheels for {tag} ({built_sha}):")
    for name in sorted(staged_files):
        print(f"  {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    p_verify = sub.add_parser("verify-wheels")
    p_verify.add_argument("--package", required=True)
    p_verify.add_argument("--artifact-prefix", required=True)
    p_verify.add_argument("--pkg-version", required=True)
    p_verify.add_argument("--stage-root", default="staged-wheels")
    p_verify.add_argument("--unpack-linux-so", action="store_true")
    p_verify.set_defaults(func=verify_wheels)

    p_stage = sub.add_parser("stage-publish")
    p_stage.add_argument("--artifact-prefix", required=True)
    p_stage.add_argument("--stage-root", default="staged")
    p_stage.add_argument("--out-dir", default="publish-dist")
    p_stage.set_defaults(func=stage_publish)

    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
